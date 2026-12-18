#define _GNU_SOURCE
#include <elf.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/ptrace.h>
#include <sys/signalfd.h>
#include <sys/stat.h>
#include <sys/uio.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

/* IRPB v1, Linux x86-64. The traced process never inherits protocol pipes. */
enum { FRAME = 16 << 20, SNAP = 4 << 20, QUEUE = 4 << 20, ROWS = 4096,
       PROBES = 4096, EVENTS = 8192, REGS = 44, STEPS = 1000000 };
enum { HELLO=1, SNAPSHOT, INSTALL, REMOVE, RUN, DRAIN, APPLY, CHECKPOINT, RESTORE, RELEASE };
enum { EXEC, TRANSFER, WATCH, CALL };
enum { HIT, EDGE, ACCESS, SAMPLE, VPTR, CAPTURE, STOP_EVENT, OMITTED, REG_CAPTURE, WATCH_HIT };
enum { LIMIT, FIRED, RETURNED, EXITED, FAULT, EXTERNAL, MISSING };
enum { BAD_SPAN=5, BAD_ADDR, NO_MEMORY, READ_ONLY, ALIGNMENT, BOUNDARY, NO_REG,
       REG_WIDTH, UNKNOWN_REG, NO_PROBE, UNSUPPORTED=16, BAD_PROBE, BAD_EPOCH,
       BAD_ID, PROTOCOL=22, REMOTE_IO, BAD_FLAGS, TOO_LARGE=26, STEP_BUDGET,
       QUEUE_FULL=29 };
typedef struct { unsigned char *data; size_t len, cap; bool bad; } Bytes;
typedef struct { uint64_t start, end; } Span;
typedef struct { uint64_t lo, hi, off, inode; char perms[5]; } Map;
typedef struct { uint64_t addr; unsigned refs; unsigned char byte; } Breakpoint;
typedef struct {
    uint64_t id, addr, regs;
    int type, kind, mode, hw;
    unsigned size;
    bool vptr, slot, target, delta;
    unsigned receiver;
    int64_t offset, vptr_offset;
    struct { unsigned reg, len; int64_t offset; } slices[32];
    unsigned nslices;
    unsigned char old[8];
} Probe;

typedef struct {
    struct user_regs_struct gp;
    struct user_fpregs_struct fp;
    bool have_fp;
} Registers;

static unsigned char request[FRAME], response[FRAME], event[SNAP], queue[QUEUE];
static size_t queue_len, queue_cost, event_count, event_sizes[EVENTS], event_limit=EVENTS;
static size_t causal_len, causal_cost, causal_count;
static bool capped, session_poisoned;
/* The encoded ReturnBoundary is its own stable key across observer breaks. */
static struct {
    unsigned char key[14];
    size_t len;
    uint64_t addr, min_sp;
    unsigned spreg;
    bool check_sp;
} return_goal;
static Bytes out, err;
static unsigned char error[64];
static struct { uint64_t start, end; bool executable; } loads[ROWS];
static unsigned nloads, npoints, nprobes;
static uint64_t base, epoch, next_id = 1, last_pc;
static unsigned char digest[20];
static Probe probes[PROBES];
static Breakpoint points[PROBES + 1];
static unsigned hw[4]; /* one-based probe array indices */
static pid_t child;
static int wake_fd = -1, terminal = -1, terminal_code;
static bool peer_closed, consumed_exec;
static int pending_signal;

static uint64_t decode(const unsigned char *p, unsigned n, bool big) {
    uint64_t v = 0;
    for (unsigned i = 0; i < n; ++i) v |= (uint64_t)p[big ? n-1-i : i] << (8*i);
    return v;
}
static unsigned char *take(Bytes *b, size_t n) {
    if (n > b->cap - b->len) { b->bad = true; return NULL; }
    unsigned char *p = b->data + b->len; b->len += n; return p;
}
static uint64_t get(Bytes *b, unsigned n) {
    const unsigned char *p = take(b, n); return p ? decode(p, n, false) : 0;
}
static void put(Bytes *b, uint64_t x, unsigned n) {
    unsigned char *p = take(b, n);
    if (p) for (unsigned i = 0; i < n; ++i) p[i] = (unsigned char)(x >> (8*i));
}
static void raw(Bytes *b, const void *p, size_t n) {
    void *d = take(b, n); if (d && n) memcpy(d, p, n);
}
static void number_at(Bytes *b, size_t at, uint64_t x) {
    Bytes field = {b->data + at, 0, 4, false}; put(&field, x, 4);
}
static void blob(Bytes *b, const void *p, unsigned n) { put(b, n, 4); raw(b, p, n); }
static bool signal_abort(void) {
    struct signalfd_siginfo info;
    if (read(wake_fd,&info,sizeof info)==(ssize_t)sizeof info && info.ssi_signo!=SIGCHLD)
        peer_closed=true;
    return peer_closed;
}
static bool full_io(int fd, void *p, size_t n, bool writing) {
    unsigned char *data = p;
    while (n) {
        if (!writing && wake_fd>=0) {
            struct pollfd fds[2]={{fd,POLLIN,0},{wake_fd,POLLIN,0}};
            if (poll(fds,2,-1)<0) { if (errno==EINTR) continue; return false; }
            if (fds[1].revents && signal_abort()) return false;
            if (!fds[0].revents) continue;
        }
        ssize_t got = writing ? write(fd, data, n) : read(fd, data, n);
        if (got < 0 && errno == EINTR) continue;
        if (got <= 0) return false;
        data += got; n -= (size_t)got;
    }
    return true;
}
static bool frame(unsigned tag, Bytes b) {
    unsigned char h[12] = {'I','R','P','B',1,(unsigned char)tag};
    Bytes field = {h, 8, sizeof h, false}; put(&field, b.len, 4);
    return !b.bad && full_io(STDOUT_FILENO, h, sizeof h, true) && full_io(STDOUT_FILENO, b.data, b.len, true);
}
static bool failure(unsigned tag) { put(&err, tag, 1); return false; }
static bool value_error(unsigned tag, uint64_t value, unsigned n) {
    failure(tag); put(&err, value, n); return false;
}
static bool span_error(unsigned tag, uint64_t addr, uint64_t len) {
    value_error(tag, addr, 8); put(&err, len, 8); return false;
}
static bool valid_span(uint64_t a, uint64_t n) { return n && n <= UINT64_MAX - a; }
static bool relative(uint64_t b, int64_t d, uint64_t *a) {
    *a = b + (uint64_t)d; return d < 0 ? *a <= b : *a >= b;
}
static bool complete(Bytes b) { return !b.bad && b.len == b.cap; }
static bool module(uint64_t addr) {
    for (unsigned i=0; i<nloads; ++i) if (addr >= loads[i].start && addr < loads[i].end) return true;
    return false;
}
static void coord(Bytes *b, uint64_t pc) { put(b,0,4); put(b,pc-base,8); }
static void location(Bytes *b, uint64_t pc) {
    bool external=!module(pc);
    put(b,external,1); put(b,0,4); put(b,external ? pc : pc-base,8);
}

/* RFC 3174: stream full blocks, then one or two padding blocks. */
static uint32_t rol(uint32_t x, unsigned n) { return (x << n) | (x >> (32-n)); }
static void sha_block(uint32_t h[5], const unsigned char p[64]) {
    uint32_t w[80];
    for (unsigned i=0; i<16; ++i) w[i] = (uint32_t)decode(p+4*i, 4, true);
    for (unsigned i=16; i<80; ++i) w[i] = rol(w[i-3]^w[i-8]^w[i-14]^w[i-16], 1);
    uint32_t a=h[0], b=h[1], c=h[2], d=h[3], e=h[4];
    for (unsigned i=0; i<80; ++i) {
        uint32_t f, k;
        if (i<20) { f=(b&c)|(~b&d); k=0x5a827999; }
        else if (i<40) { f=b^c^d; k=0x6ed9eba1; }
        else if (i<60) { f=(b&c)|(b&d)|(c&d); k=0x8f1bbcdc; }
        else { f=b^c^d; k=0xca62c1d6; }
        uint32_t t=rol(a,5)+f+e+k+w[i]; e=d; d=c; c=rol(b,30); b=a; a=t;
    }
    h[0]+=a; h[1]+=b; h[2]+=c; h[3]+=d; h[4]+=e;
}
static bool sha_file(int fd) {
    uint32_t h[5]={0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0};
    unsigned char block[32768]; uint64_t total=0; size_t tail=0;
    for (;;) {
        ssize_t got=read(fd,block+tail,sizeof block-tail);
        if (got<0 && errno==EINTR) continue;
        if (got<0) return false;
        if (!got) break;
        total+=(uint64_t)got;
        size_t used=tail+(size_t)got, complete_bytes=used & ~(size_t)63;
        for (size_t i=0; i<complete_bytes; i+=64) sha_block(h,block+i);
        tail=used-complete_bytes; memmove(block,block+complete_bytes,tail);
    }
    block[tail++]=0x80;
    if (tail>56) { memset(block+tail,0,64-tail); sha_block(h,block); tail=0; }
    memset(block+tail,0,56-tail);
    for (unsigned i=0;i<8;++i) block[63-i]=(unsigned char)((total*8)>>(8*i));
    sha_block(h,block);
    for (unsigned i=0;i<20;++i) digest[i]=(unsigned char)(h[i/4]>>(24-8*(i%4)));
    return true;
}

static FILE *proc(const char *file) {
    char path[64]; snprintf(path,sizeof path,"/proc/%ld/%s",(long)child,file); return fopen(path,"re");
}
static bool next_map(FILE *f, Map *m) {
    char line[256]; unsigned long long lo,hi,off,ino;
    if (!fgets(line,sizeof line,f) || sscanf(line,"%llx-%llx %4s %llx %*x:%*x %llu",&lo,&hi,m->perms,&off,&ino)!=5)
        return false;
    if (!strchr(line,'\n')) { int c; do { c=fgetc(f); } while (c!=EOF && c!='\n'); }
    m->lo=lo; m->hi=hi; m->off=off; m->inode=ino; return true;
}
static bool wait_child(int *status) {
    for (;;) {
        pid_t pid=waitpid(child,status,__WALL|WNOHANG);
        if (pid>0) return true;
        if (pid<0 && errno==EINTR) continue;
        if (pid<0) return false;
        struct pollfd fds[2]={{STDIN_FILENO,POLLRDHUP,0},{wake_fd,POLLIN,0}};
        if (poll(fds,2,-1)<0) { if (errno==EINTR) continue; return false; }
        if (fds[0].revents) { peer_closed=true; return false; }
        if (fds[1].revents && signal_abort()) return false;
    }
}
static void cleanup(void) {
    if (child>0) kill(child,SIGKILL);
    int status;
    for (;;) {
        pid_t pid=waitpid(-1,&status,__WALL);
        if (pid<0 && errno==EINTR) continue;
        if (pid<0) break;
        if (WIFSTOPPED(status)) { kill(pid,SIGKILL); ptrace(PTRACE_CONT,pid,0,0); }
    }
}
static bool launch(int fd, char **argv, uint64_t ph_vaddr, uint64_t ph_offset, bool pie) {
    struct stat st; if (fstat(fd,&st)<0) return false;
    sigset_t mask, oldmask; sigemptyset(&mask); sigaddset(&mask,SIGCHLD); sigaddset(&mask,SIGTERM); sigaddset(&mask,SIGINT);
    if (sigprocmask(SIG_BLOCK,&mask,&oldmask)<0 || (wake_fd=signalfd(-1,&mask,SFD_CLOEXEC|SFD_NONBLOCK))<0) return false;
#ifdef PR_SET_CHILD_SUBREAPER
    if (prctl(PR_SET_CHILD_SUBREAPER,1,0,0,0)<0 && errno!=EINVAL) return false;
#endif
    pid_t parent=getpid(); child=fork();
    if (child==0) {
        if (prctl(PR_SET_PDEATHSIG,SIGKILL)<0 || getppid()!=parent) _exit(126);
        int null=open("/dev/null",O_RDWR|O_CLOEXEC);
        if (null<0 || dup2(null,STDIN_FILENO)<0 || dup2(STDERR_FILENO,STDOUT_FILENO)<0 || sigprocmask(SIG_SETMASK,&oldmask,NULL)<0) _exit(126);
        close(null);
        signal(SIGPIPE,SIG_DFL);
        if (ptrace(PTRACE_TRACEME,0,0,0)<0) { perror("runtime target ptrace"); _exit(126); }
        extern char **environ;
        fexecve(fd,argv,environ); perror("runtime target exec"); _exit(126);
    }
    int status;
    if (child<0 || !wait_child(&status)) { if (!peer_closed) perror("runtime target wait"); return false; }
    if (!WIFSTOPPED(status)) { fprintf(stderr,"runtime target: exited before initial stop (status %#x)\n",status); child=0; return false; }
    unsigned options=PTRACE_O_EXITKILL|PTRACE_O_TRACEFORK|PTRACE_O_TRACEVFORK|PTRACE_O_TRACECLONE|PTRACE_O_TRACEEXEC;
    if (ptrace(PTRACE_SETOPTIONS,child,0,(void *)(uintptr_t)options)<0) { perror("runtime target ptrace options"); return false; }
    FILE *f=proc("auxv"); if (!f) { perror("runtime target auxv"); return false; }
    Elf64_auxv_t aux; uint64_t ph=0;
    while (fread(&aux,sizeof aux,1,f)==1 && aux.a_type!=AT_NULL) if (aux.a_type==AT_PHDR) ph=aux.a_un.a_val;
    fclose(f);
    if (!ph || ph<ph_vaddr || (!pie && ph!=ph_vaddr)) {
        fprintf(stderr,"runtime target: AT_PHDR %#llx does not match ELF %#llx\n",(unsigned long long)ph,(unsigned long long)ph_vaddr);
        return false;
    }
    base=ph-ph_vaddr;
    Map m; bool match=false; f=proc("maps"); if (!f) { perror("runtime target maps"); return false; }
    while (next_map(f,&m)) if (m.lo<=ph && ph<m.hi) {
        /* Overlay filesystems may report the backing device in maps. The
         * executable is already fixed by fexecve of the verified descriptor. */
        match=m.inode==st.st_ino && m.off+ph-m.lo==ph_offset;
        break;
    }
    fclose(f);
    for (unsigned i=0;i<nloads;++i) {
        if (loads[i].end>UINT64_MAX-base) return false;
        loads[i].start+=base; loads[i].end+=base;
    }
    if (!match) fprintf(stderr,"runtime target: AT_PHDR mapping does not match the executable file offset and inode\n");
    return match;
}
static bool image(int fd, char **argv) {
    Elf64_Ehdr h; Elf64_Phdr p;
    if (pread(fd,&h,sizeof h,0)!=(ssize_t)sizeof h || memcmp(h.e_ident,ELFMAG,SELFMAG) ||
        h.e_ident[EI_CLASS]!=ELFCLASS64 || h.e_ident[EI_DATA]!=ELFDATA2LSB || h.e_machine!=EM_X86_64 ||
        (h.e_type!=ET_DYN && h.e_type!=ET_EXEC) || !h.e_phnum || h.e_phnum>ROWS || h.e_phentsize!=sizeof p ||
        h.e_phoff>INT64_MAX-(uint64_t)h.e_phnum*sizeof p) return false;
    uint64_t ph=0, derived=0, phlen=(uint64_t)h.e_phnum*sizeof p;
    bool have_ph=false, have_derived=false;
    for (unsigned i=0;i<h.e_phnum;++i) {
        if (pread(fd,&p,sizeof p,(off_t)(h.e_phoff+i*sizeof p))!=(ssize_t)sizeof p) return false;
        if (p.p_type==PT_PHDR) { ph=p.p_vaddr; have_ph=true; }
        if (p.p_type!=PT_LOAD || !p.p_memsz) continue;
        if (!valid_span(p.p_vaddr,p.p_memsz) || p.p_filesz>p.p_memsz) return false;
        loads[nloads].start=p.p_vaddr;
        loads[nloads].end=p.p_vaddr+p.p_memsz;
        loads[nloads++].executable=(p.p_flags&PF_X)!=0;
        if (h.e_phoff>=p.p_offset && phlen<=p.p_filesz && h.e_phoff-p.p_offset<=p.p_filesz-phlen) {
            derived=p.p_vaddr+(h.e_phoff-p.p_offset); have_derived=true;
        }
    }
    return nloads && (have_ph || have_derived) && (!have_ph || !have_derived || ph==derived) &&
        launch(fd,argv,have_ph ? ph : derived,h.e_phoff,h.e_type==ET_DYN);
}

static long peek(enum __ptrace_request op, uint64_t a) { errno=0; return ptrace(op,child,(void *)(uintptr_t)a,0); }
static bool poke(enum __ptrace_request op, uint64_t a, unsigned long word) {
    return ptrace(op,child,(void *)(uintptr_t)a,(void *)(uintptr_t)word)==0;
}
static size_t memory(uint64_t addr, void *buf, size_t n, bool writing) {
    struct iovec local={buf,n}, remote={(void *)(uintptr_t)addr,n};
    ssize_t done=writing ? process_vm_writev(child,&local,1,&remote,1,0) : process_vm_readv(child,&local,1,&remote,1,0);
    size_t i=done>0 ? (size_t)done : 0;
    while (i<n) {
        uint64_t p=addr+i, aligned=p & ~(uint64_t)(sizeof(long)-1);
        size_t off=(size_t)(p-aligned), count=sizeof(long)-off;
        if (count>n-i) count=n-i;
        long word=0;
        if (!writing || count!=sizeof word) { word=peek(PTRACE_PEEKDATA,aligned); if (errno) break; }
        if (writing) {
            memcpy((unsigned char *)&word+off,(unsigned char *)buf+i,count);
            if (!poke(PTRACE_POKEDATA,aligned,(unsigned long)word)) break;
        } else memcpy((unsigned char *)buf+i,(unsigned char *)&word+off,count);
        i+=count;
    }
    return i;
}
static bool byte_at(uint64_t a, unsigned char v) { return memory(a,&v,1,true)==1; }
static Breakpoint *find_point(uint64_t addr) {
    for (unsigned i=0;i<npoints;++i) if (points[i].refs && points[i].addr==addr) return &points[i];
    return NULL;
}
/* Internal continuations may be external; user probes must additionally
 * pass parse_address. A data mapping is never an instruction patch site. */
static bool executable(uint64_t addr) {
    for (unsigned i=0;i<nloads;++i)
        if (addr>=loads[i].start && addr<loads[i].end && !loads[i].executable) return false;
    FILE *f=proc("maps"); if (!f) return false;
    Map m; bool ok=false;
    while (next_map(f,&m)) if (m.hi>addr) { ok=addr>=m.lo && m.perms[2]=='x'; break; }
    fclose(f); return ok;
}
static Breakpoint *add_point(uint64_t addr) {
    if (!executable(addr)) return NULL;
    Breakpoint *p=find_point(addr);
    if (p) { ++p->refs; return p; }
    unsigned i=0; while (i<npoints && points[i].refs) ++i;
    unsigned char byte;
    if (i>PROBES || memory(addr,&byte,1,false)!=1 || byte==0xcc || !byte_at(addr,0xcc)) return NULL;
    if (i==npoints) ++npoints;
    points[i]=(Breakpoint){addr,1,byte}; return &points[i];
}
static bool remove_point(Breakpoint *p) {
    if (p->refs==1 && child && terminal<0 && !byte_at(p->addr,p->byte)) return false;
    --p->refs;
    while (npoints && !points[npoints-1].refs) --npoints;
    return true;
}
static size_t read_mem(uint64_t addr, unsigned char *data, size_t len) {
    size_t n=memory(addr,data,len,false);
    for (unsigned i=0;i<npoints;++i) if (points[i].refs && points[i].addr>=addr && points[i].addr-addr<n)
        data[points[i].addr-addr]=points[i].byte;
    return n;
}
static int transfer_kind(uint64_t at) {
    unsigned char opcode[15]; size_t n=read_mem(at,opcode,sizeof opcode);
    unsigned i=0;
    for (;i<n;++i) {
        unsigned b=opcode[i];
        if ((b<0x40 || b>0x4f) && b!=0x66 && b!=0x67 && b!=0xf2 && b!=0xf3 &&
            b!=0x26 && b!=0x2e && b!=0x36 && b!=0x3e && b!=0x64 && b!=0x65) break;
    }
    if (i==n) return -1;
    if (opcode[i]==0xe8 && n-i>=5) return 2;
    if (opcode[i]!=0xff || n-i<2) return -1;
    unsigned form=opcode[i+1]>>3&7;
    return form==2 ? 0 : form==4 ? 1 : -1;
}

static const size_t gp_offsets[]={
#define REG(r) offsetof(struct user_regs_struct,r)
    REG(rax),REG(rbx),REG(rcx),REG(rdx),REG(rsi),REG(rdi),REG(rbp),REG(rsp),REG(r8),REG(r9),REG(r10),
    REG(r11),REG(r12),REG(r13),REG(r14),REG(r15),REG(rip),REG(eflags),REG(fs_base),REG(gs_base)
#undef REG
};
static const unsigned flags[]={0,2,4,6,7,11,10};
static unsigned reg_index(unsigned w) {
    if (w<18) return w;
    if (w>=0x8011 && w<=0x8016) return w-0x8011+20;
    if (w==0x8018) return 26;
    if (w==0x8019 || w==0x801a) return w-0x8019+18;
    if (w==0x8017) return 27;
    if (w>=0x8020 && w<=0x802f) return w-0x8020+28;
    return REGS;
}
static unsigned reg_wire(unsigned r) {
    if (r<18) return r;
    if (r<20) return 0x8019+r-18;
    if (r<26) return 0x8011+r-20;
    if (r==26) return 0x8018;
    if (r==27) return 0x8017;
    return 0x8020+r-28;
}
static unsigned reg_width(unsigned r) { return r<20 ? 64 : r<27 ? 1 : r==27 ? 32 : 128; }
static unsigned raw_reg(unsigned r) {
    static const unsigned gpr[]={0,3,1,2,6,7,5,4,8,9,10,11,12,13,14,15,16,65535};
    return r<18 ? gpr[r] : reg_wire(r)&0x7fff;
}
static unsigned reg_arg(Bytes *b) {
    unsigned r=reg_index((unsigned)get(b,2)); if (r==REGS) b->bad=true; return r;
}
static void reg_value(Registers *r, unsigned i, unsigned char v[16]) {
    if (i<20) memcpy(v,(unsigned char *)&r->gp+gp_offsets[i],8);
    else if (i<27) v[0]=(unsigned char)((r->gp.eflags>>flags[i-20])&1);
    else if (i==27) memcpy(v,&r->fp.mxcsr,4);
    else memcpy(v,&r->fp.xmm_space[4*(i-28)],16);
}
static uint64_t word(Registers *r, unsigned i) {
    unsigned char v[16]={0}; reg_value(r,i,v); return decode(v,8,false);
}
static void set_reg(Registers *r, unsigned i, const unsigned char *val) {
    if (i<20) memcpy((unsigned char *)&r->gp+gp_offsets[i],val,8);
    else if (i<27) {
        uint64_t mask=UINT64_C(1)<<flags[i-20]; r->gp.eflags=(r->gp.eflags&~mask)|(*val ? mask : 0);
    } else if (i==27) memcpy(&r->fp.mxcsr,val,4);
    else memcpy(&r->fp.xmm_space[4*(i-28)],val,16);
}
static bool get_regs(Registers *r, uint64_t mask) {
    r->have_fp=mask>>27;
    return (child>0 && terminal<0 && ptrace(PTRACE_GETREGS,child,0,&r->gp)==0 &&
            (!r->have_fp || ptrace(PTRACE_GETFPREGS,child,0,&r->fp)==0)) || failure(REMOTE_IO);
}
static bool extra_regs(Registers *r, uint64_t mask) {
    if (!(mask>>27) || r->have_fp) return true;
    r->have_fp=ptrace(PTRACE_GETFPREGS,child,0,&r->fp)==0; return r->have_fp || failure(REMOTE_IO);
}
static void reg_map(Bytes *b, Registers *r, uint64_t mask, bool bits) {
    put(b,(unsigned)__builtin_popcountll(mask),4);
    for (unsigned w=0;w<=0x802f;) {
        unsigned i=reg_index(w);
        if (i<REGS && (mask>>i&1)) {
            unsigned char v[16]={0}; unsigned width=reg_width(i); reg_value(r,i,v); put(b,w,2);
            if (bits) { put(b,width,2); raw(b,v,(width+7)/8); } else raw(b,v,8);
        }
        w=w==17 ? 0x8011 : w+1;
    }
}
static uint64_t reg_list(Bytes *in) {
    size_t n=(size_t)get(in,4); uint64_t regs=0;
    if (n>ROWS) { in->bad=true; return 0; }
    for (size_t i=0;i<n && !in->bad;++i) { unsigned r=reg_arg(in); if (r<REGS) regs|=UINT64_C(1)<<r; }
    return regs;
}
static bool parse_address(Bytes *in, uint64_t *addr) {
    uint64_t context=get(in,4), pc=get(in,8); *addr=pc+base;
    return !in->bad && context==0 && *addr>=pc && module(*addr);
}
static bool read_pointer(uint64_t addr, unsigned width, unsigned endian, uint64_t *pointer) {
    unsigned char buf[8];
    if (!valid_span(addr,width)) return span_error(BAD_SPAN,addr,width);
    if (read_mem(addr,buf,width)!=width) return span_error(NO_MEMORY,addr,width);
    *pointer=decode(buf,width,endian!=0); return true;
}
static int span_order(const void *a, const void *b) {
    const Span *x=a,*y=b; return (x->start>y->start)-(x->start<y->start);
}
static bool add_span(Span spans[ROWS], unsigned *n, uint64_t a, uint64_t len, uint64_t *bytes) {
    if (!valid_span(a,len)) return span_error(BAD_SPAN,a,len);
    if (len>SNAP-*bytes) return value_error(TOO_LARGE,len>UINT64_MAX-*bytes ? UINT64_MAX : *bytes+len,8);
    if (*n==ROWS) return value_error(TOO_LARGE,*n+1,8);
    *bytes+=len; spans[(*n)++]=(Span){a,a+len}; return true;
}
static bool capture(Bytes *out, const Span *spans, unsigned n) {
    size_t count_at=out->len; put(out,0,4); unsigned rows=0;
    FILE *f=n ? proc("maps") : NULL;
    if (n && !f) return failure(REMOTE_IO);
    Map m={0}; bool ok=true, writable=false; uint64_t end=0; size_t len_at=0;
    for (unsigned i=0;i<n && ok;++i) {
        uint64_t addr=spans[i].start<end ? end : spans[i].start;
        while (addr<spans[i].end) {
            while (m.hi<=addr && next_map(f,&m)) {}
            uint64_t limit=spans[i].end<m.hi ? spans[i].end : m.hi;
            if (addr<m.lo || addr>=m.hi || m.perms[0]!='r') {
                uint64_t stop=addr<m.lo && m.lo<spans[i].end ? m.lo : m.hi>addr ? limit : spans[i].end;
                ok=span_error(NO_MEMORY,addr,stop-addr); break;
            }
            bool w=m.perms[1]=='w';
            if (!rows || addr!=end || w!=writable) {
                if (++rows>ROWS) { ok=failure(REMOTE_IO); break; }
                put(out,addr,8); put(out,w,1); len_at=out->len; put(out,0,4); writable=w;
            }
            unsigned len=(unsigned)(limit-addr);
            uint64_t previous=decode(out->data+len_at,4,false);
            unsigned char *data=take(out,len);
            if (!data || read_mem(addr,data,len)!=len) { ok=span_error(NO_MEMORY,addr,len); break; }
            number_at(out,len_at,previous+len); addr=end=limit;
        }
    }
    if (f) fclose(f);
    number_at(out,count_at,rows); return ok;
}
/* A candidate link is not a request to read through a permission boundary.
 * Check map coverage before accepting the node into a speculative prefix. */
static bool readable_node(uint64_t addr, uint64_t len, bool *mapped) {
    *mapped=false;
    if (!valid_span(addr,len)) return true;
    FILE *f=proc("maps"); if (!f) return failure(REMOTE_IO);
    Map m; uint64_t end=addr+len;
    while (next_map(f,&m)) {
        if (m.hi<=addr) continue;
        if (m.lo>addr || m.perms[0]!='r') break;
        if (m.hi>=end) { *mapped=true; break; }
        addr=m.hi;
    }
    bool ok=!ferror(f); fclose(f);
    return ok || failure(REMOTE_IO);
}
static bool snapshot(Bytes *in) {
    unsigned char endings[ROWS*9]; Bytes ends={endings,0,sizeof endings,false}; unsigned chases=0;
    uint64_t regs=reg_list(in), size=0; Registers r;
    unsigned count=(unsigned)get(in,4), n=0; Span spans[ROWS];
    if (in->bad || count>ROWS) return false;
    if (!get_regs(&r,regs)) return false;
    for (unsigned i=0;i<count && !in->bad;++i) {
        unsigned kind=(unsigned)get(in,1); uint64_t addr=0,len;
        if (kind==0) { addr=get(in,8); len=get(in,8); }
        else if (kind<=2) {
            unsigned reg=reg_arg(in); if (in->bad) return false;
            if (reg_width(reg)>64) { value_error(REG_WIDTH,raw_reg(reg),2); put(&err,64,2); put(&err,reg_width(reg),2); return false; }
            if (!extra_regs(&r,UINT64_C(1)<<reg)) return false;
            addr=word(&r,reg);
            if (kind==2) {
                unsigned steps=(unsigned)get(in,4); if (steps>ROWS) return false;
                unsigned char *offsets=take(in,steps*8);
                unsigned mode=(unsigned)get(in,1), node_len=(unsigned)get(in,4);
                unsigned width=(unsigned)get(in,2), endian=(unsigned)get(in,1);
                int64_t final_offset=(int64_t)get(in,8); len=get(in,4);
                if (in->bad || mode>1 || !width || width>64 || width%8 || endian>1 || !len) return false;
                ++chases;
                for (unsigned j=0;;++j) {
                    if (!addr) { put(&ends,0,1); break; }
                    int64_t off=j==steps ? final_offset : (int64_t)decode(offsets+8*j,8,false);
                    uint64_t cell, bytes=j==steps ? len : node_len>width/8 ? node_len : width/8;
                    if (!relative(addr,off,&cell)) return value_error(BAD_ADDR,addr,8);
                    if (mode==1 && bytes<=SNAP-size) {
                        bool mapped;
                        if (!readable_node(cell,bytes,&mapped)) return false;
                        /* A readable mapping can extend beyond its backing file.
                         * Admit the complete node, including a final slice, or none. */
                        if (!mapped || read_mem(cell,event,bytes)!=bytes) { put(&ends,2,1); put(&ends,cell,8); break; }
                    }
                    if (!add_span(spans,&n,cell,bytes,&size)) return false;
                    if (j==steps) { put(&ends,1,1); break; }
                    if (mode==1) addr=decode(event,width/8,endian!=0);
                    else if (!read_pointer(cell,width/8,endian,&addr)) return false;
                }
                continue;
            }
            int64_t off=(int64_t)get(in,8); len=get(in,4);
            uint64_t start; if (!relative(addr,off,&start)) return value_error(BAD_ADDR,addr,8); addr=start;
        } else return false;
        if (in->bad || !add_span(spans,&n,addr,len,&size)) return false;
    }
    if (!complete(*in)) return false;
    qsort(spans,n,sizeof *spans,span_order);
    location(&out,r.gp.rip); reg_map(&out,&r,regs,true);
    if (!capture(&out,spans,n)) return false;
    put(&out,epoch,8); put(&out,chases,4); raw(&out,ends.data,ends.len); return !ends.bad;
}

/* State mutation has no debugger override: establish readable, writable
 * coverage and reject overlap with an armed instruction before committing. */
static bool preflight(uint64_t addr, uint64_t len) {
    if (!valid_span(addr,len)) return span_error(BAD_SPAN,addr,len);
    for (unsigned i=0;i<npoints;++i) if (points[i].refs && points[i].addr>=addr && points[i].addr-addr<len)
        return span_error(READ_ONLY,points[i].addr,1);
    FILE *f=proc("maps"); if (!f) return failure(REMOTE_IO);
    uint64_t end=addr+len; Map m; bool ok=true;
    while (addr<end) {
        if (!next_map(f,&m)) { ok=span_error(NO_MEMORY,addr,end-addr); break; }
        if (m.hi<=addr) continue;
        uint64_t limit=m.hi<end ? m.hi : end;
        if (m.lo>addr || m.perms[0]!='r') { ok=span_error(NO_MEMORY,addr,limit-addr); break; }
        if (m.perms[1]!='w') { ok=span_error(READ_ONLY,addr,limit-addr); break; }
        while (addr<limit) {
            size_t n=limit-addr>sizeof event ? sizeof event : (size_t)(limit-addr);
            if (read_mem(addr,event,n)!=n) { ok=span_error(NO_MEMORY,addr,n); break; }
            addr+=n;
        }
        if (!ok) break;
    }
    fclose(f); return ok;
}
static bool apply(Bytes *in) {
    if (epoch==UINT64_MAX) return failure(BAD_EPOCH);
    Registers r; unsigned n=(unsigned)get(in,4); if (in->bad || n>REGS) return false;
    size_t first=in->len; uint64_t mask=0; unsigned prev=0;
    for (unsigned i=0;i<n;++i) {
        unsigned w=(unsigned)get(in,2), reg=reg_index(w), width=(unsigned)get(in,2);
        if (in->bad || (i && prev>=w) || reg==REGS || width!=reg_width(reg)) return false;
        const unsigned char *v=take(in,(width+7)/8);
        if (!v || (width==1 && *v>1)) return false;
        mask|=UINT64_C(1)<<reg; prev=w;
    }
    Bytes mem=*in; unsigned count=(unsigned)get(in,4); if (count>ROWS) return false;
    for (unsigned i=0;i<count && !in->bad;++i) {
        uint64_t a=get(in,8); unsigned len=(unsigned)get(in,4);
        if (!take(in,len) || !preflight(a,len)) return false;
    }
    if (!complete(*in) || !get_regs(&r,mask)) return false;
    in->len=first;
    for (unsigned i=0;i<n;++i) {
        unsigned reg=reg_arg(in); unsigned width=(unsigned)get(in,2);
        const unsigned char *v=take(in,(width+7)/8);
        if (reg>=20 && reg<27 && (mask>>17&1) && ((r.gp.eflags>>flags[reg-20])&1)!=*v)
            return value_error(BAD_FLAGS,raw_reg(reg),2);
        set_reg(&r,reg,v);
    }
    /* Any failure past this point may leave architectural state changed. */
    session_poisoned=true;
    get(&mem,4);
    for (unsigned i=0;i<count;++i) {
        uint64_t addr=get(&mem,8); unsigned len=(unsigned)get(&mem,4); unsigned char *data=take(&mem,len);
        struct iovec local={data,len}, remote={(void *)(uintptr_t)addr,len};
        if (process_vm_writev(child,&local,1,&remote,1,0)!=(ssize_t)len) return span_error(NO_MEMORY,addr,len);
    }
    if ((mask>>16&1) && r.gp.rip!=last_pc) consumed_exec=false;
    last_pc=r.gp.rip;
    if (r.have_fp && ptrace(PTRACE_SETFPREGS,child,0,&r.fp)<0) return failure(REMOTE_IO);
    if ((mask & ((UINT64_C(1)<<27)-1)) && ptrace(PTRACE_SETREGS,child,0,&r.gp)<0) return failure(REMOTE_IO);
    if (count) for (unsigned i=0;i<4;++i) if (hw[i]) {
        Probe *p=&probes[hw[i]-1];
        if (read_mem(p->addr,p->old,p->size)!=p->size) return span_error(NO_MEMORY,p->addr,p->size);
    }
    /* Wire registers 16 and 7 are RIP and RSP. A redirected frame owns
     * a new return token, unlike a pause at an observer breakpoint. */
    if ((mask>>16&1) || (mask>>7&1)) return_goal.len=0;
    session_poisoned=false;
    ++epoch; return true;
}
static uint64_t debug_offset(unsigned n) { return offsetof(struct user,u_debugreg)+(uint64_t)n*sizeof(long); }
static bool set_watch(void) {
    unsigned long control=0;
    for (unsigned i=0;i<4;++i) if (hw[i]) {
        const Probe *p=&probes[hw[i]-1];
        unsigned size=p->size==1 ? 0 : p->size==2 ? 1 : p->size==4 ? 3 : 2;
        if (!poke(PTRACE_POKEUSER,debug_offset(i),p->addr)) return failure(REMOTE_IO);
        control|=(1UL<<(2*i)) | ((unsigned long)((p->kind==1 ? 1 : 3)|(size<<2))<<(16+4*i));
    }
    return poke(PTRACE_POKEUSER,debug_offset(6),0) && poke(PTRACE_POKEUSER,debug_offset(7),control) ? true : failure(REMOTE_IO);
}
static Probe *probe(uint64_t id) {
    if (id) for (unsigned i=0;i<nprobes;++i) if (probes[i].id==id) return &probes[i];
    return NULL;
}
static bool install(Bytes *in) {
    Probe p={.hw=-1};
    p.type=(int)get(in,1);
    if (p.type==WATCH) {
        p.addr=get(in,8); uint64_t n=get(in,8); p.kind=(int)get(in,1);
        if (n!=1 && n!=2 && n!=4 && n!=8) return failure(BAD_PROBE);
        if (!valid_span(p.addr,n)) return span_error(BAD_SPAN,p.addr,n);
        if (p.addr%n) return span_error(ALIGNMENT,p.addr,n);
        if (p.kind!=1 && p.kind!=2) return failure(BAD_PROBE);
        p.size=(unsigned)n;
    } else if (p.type==EXEC || p.type==TRANSFER || p.type==CALL) {
        if (!parse_address(in,&p.addr)) return failure(BAD_PROBE);
        if (p.type==TRANSFER && (p.kind=(int)get(in,1))>2) return false;
    } else return false;
    unsigned count=(unsigned)get(in,4); if (count>32) return false;
    bool seen_count=false;
    for (unsigned i=0;i<count && !in->bad;++i) {
        switch (get(in,1)) {
        case 0: if (seen_count) return false; seen_count=true; break;
        case 1: p.regs|=reg_list(in); break;
        case 2: if (p.type!=TRANSFER && p.type!=CALL) return false; p.target=true; break;
        case 3:
            if (p.vptr || p.type==WATCH) return false;
            p.vptr=true; p.receiver=reg_arg(in); p.offset=(int64_t)get(in,8);
            unsigned slot=(unsigned)get(in,1); if (slot>1 || p.receiver>=16) return false;
            p.slot=slot!=0; if (slot) p.vptr_offset=(int64_t)get(in,8); break;
        case 4: {
            unsigned r=reg_arg(in); int64_t off=(int64_t)get(in,8); unsigned len=(unsigned)get(in,4);
            if (r>=16 || !len || len>65536) return false;
            p.slices[p.nslices].reg=r; p.slices[p.nslices].offset=off; p.slices[p.nslices++].len=len; break;
        }
        case 5: if (p.type!=WATCH) return false; p.delta=true; break;
        default: return false;
        }
    }
    p.mode=(int)get(in,1); if (!complete(*in) || p.mode>1 || (p.type==CALL && p.regs>>28)) return false;
    if (!child || terminal>=0) return failure(REMOTE_IO);
    if (p.type==TRANSFER && transfer_kind(p.addr)!=p.kind) return failure(BAD_PROBE);
    if (p.type==CALL) {
        p.kind=transfer_kind(p.addr);
        if (p.kind!=0 && p.kind!=2) return failure(BAD_PROBE);
    }
    unsigned index=0; while (index<nprobes && probes[index].id) ++index;
    if (index==PROBES) return failure(BAD_PROBE);
    if (next_id==UINT64_MAX) return failure(BAD_ID);
    p.id=next_id;
    if (p.type==WATCH) {
        for (unsigned i=0;i<4;++i) if (!hw[i]) { p.hw=(int)i; break; }
        if (p.hw<0) return failure(BAD_PROBE);
        if (read_mem(p.addr,p.old,p.size)!=p.size) return span_error(NO_MEMORY,p.addr,p.size);
        probes[index]=p; hw[p.hw]=index+1;
        if (!set_watch()) { probes[index].id=0; hw[p.hw]=0; return false; }
    } else {
        if (!add_point(p.addr)) return failure(BAD_PROBE);
        probes[index]=p;
    }
    if (index==nprobes) ++nprobes;
    put(&out,next_id++,8); return true;
}
static bool remove_probe(Bytes *in) {
    uint64_t id=get(in,8); if (!complete(*in)) return false;
    Probe *p=probe(id); if (!p) return value_error(NO_PROBE,id,8);
    if (p->hw>=0) {
        hw[p->hw]=0;
        if (child && terminal<0 && !set_watch()) { hw[p->hw]=(unsigned)(p-probes)+1; return false; }
    } else if (!remove_point(find_point(p->addr))) return failure(REMOTE_IO);
    p->id=0; while (nprobes && !probes[nprobes-1].id) --nprobes;
    return true;
}

static Bytes emit(const Probe *p, unsigned kind, uint64_t pc) {
    Bytes b={event,0,sizeof event,false}; put(&b,epoch,8); put(&b,p->id,8); put(&b,kind,1);
    if (kind==WATCH_HIT || kind==OMITTED || kind==REG_CAPTURE) location(&b,pc);
    else coord(&b,pc);
    return b;
}
static void rollback_occurrence(void) {
    queue_len=causal_len; queue_cost=causal_cost; event_count=causal_count;
}
static bool enqueue(Bytes b) {
    if (capped) return true;
    if (event_count==event_limit && event_limit<EVENTS) {
        rollback_occurrence();
        capped=true; return true;
    }
    /* Budget includes per-event and register-map storage on the Rust side. */
    size_t cost=b.len*4+768;
    if (b.bad || event_count==EVENTS || cost>QUEUE-queue_cost) { rollback_occurrence(); return failure(QUEUE_FULL); }
    event_sizes[event_count++]=b.len; memcpy(queue+queue_len,b.data,b.len); queue_len+=b.len; queue_cost+=cost; return true;
}
static bool omission(const Probe *p, uint64_t pc, unsigned kind, uint64_t addr, unsigned len) {
    Bytes b=emit(p,OMITTED,pc); put(&b,kind,1); put(&b,addr,8); if (kind==1) put(&b,len,8); return enqueue(b);
}
static bool slices(const Probe *p, Registers *r, uint64_t pc) {
    for (unsigned i=0;i<p->nslices;++i) {
        unsigned len=p->slices[i].len; uint64_t addr, v=word(r,p->slices[i].reg);
        if (!relative(v,p->slices[i].offset,&addr) || !valid_span(addr,len)) {
            if (!omission(p,pc,2,v,0)) return false;
            continue;
        }
        /* A memory projection is a partial-state sample with no register rows. */
        Bytes b={event,0,sizeof event,false}; put(&b,epoch,8); put(&b,p->id,8); put(&b,CAPTURE,1);
        char id[64];
        int chars=snprintf(id,sizeof id,"probe_%llu_%llu_%u",(unsigned long long)epoch,(unsigned long long)p->id,i);
        if (chars<0 || (size_t)chars>=sizeof id) return failure(BAD_ID);
        blob(&b,id,(unsigned)chars); location(&b,pc); put(&b,0,4);
        Span span={addr,addr+len};
        if (!capture(&b,&span,1)) {
            if (err.data[0]!=NO_MEMORY) return false;
            err.len=0; if (!omission(p,pc,1,addr,len)) return false;
            continue;
        }
        put(&b,epoch,8); put(&b,0,4); put(&b,0,1); if (!enqueue(b)) return false;
    }
    return true;
}
typedef struct { uint64_t receiver, value, missing; unsigned failure; bool valid; } Receiver;
static Receiver receiver(const Probe *p, Registers *r) {
    Receiver s={0}; uint64_t slot; unsigned char buf[8];
    if (!p->vptr) return s;
    uint64_t reg=word(r,p->receiver);
    if (!relative(reg,p->offset,&s.receiver)) { s.failure=2; s.missing=reg; }
    else if (!relative(s.receiver,p->vptr_offset,&slot) || !valid_span(slot,8)) { s.failure=2; s.missing=s.receiver; }
    else if (read_mem(slot,buf,8)!=8) { s.failure=1; s.missing=slot; }
    else { s.valid=true; s.value=decode(buf,8,false); }
    return s;
}
static bool observe(const Probe *p, Registers *r, uint64_t pc, uint64_t dst, Receiver s) {
    bool external=s.valid && !module(s.value); uint64_t value=external ? s.value : s.value-base;
    Bytes b;
    if (p->type==TRANSFER || (p->type==CALL && (p->target || !p->regs))) {
        b=emit(p,EDGE,pc); location(&b,dst); put(&b,p->kind,1);
        put(&b,s.valid,1); if (s.valid) { put(&b,external,1); put(&b,value,8); }
        put(&b,s.valid && p->slot,1); if (s.valid && p->slot) put(&b,(uint64_t)p->vptr_offset,8);
        put(&b,0,1); /* no proven function owner */
        if (!enqueue(b)) return false;
    }
    if (p->type==CALL && p->regs) {
        b=emit(p,SAMPLE,pc); location(&b,dst); reg_map(&b,r,p->regs,false); put(&b,0,1); put(&b,0,1);
        if (!enqueue(b)) return false;
    } else if (p->type==EXEC) {
        b=emit(p,HIT,pc); reg_map(&b,r,p->regs,true); if (!enqueue(b)) return false;
    }
    if (s.valid) {
        b=emit(p,VPTR,pc); put(&b,s.receiver,8); put(&b,external,1); put(&b,value,8);
        put(&b,p->slot,1); if (p->slot) put(&b,(uint64_t)p->vptr_offset,8);
        put(&b,0,1); put(&b,0,1);
        if (!enqueue(b)) return false;
    }
    if (s.failure && !omission(p,pc,s.failure,s.missing,8)) return false;
    if (p->type==TRANSFER && p->regs) {
        b=emit(p,REG_CAPTURE,pc); reg_map(&b,r,p->regs,true); if (!enqueue(b)) return false;
    }
    return p->type!=EXEC || slices(p,r,pc);
}
static bool drains(size_t *n, size_t *bytes) {
    while (*n<event_count && *n<256 && *bytes+event_sizes[*n]<=SNAP) *bytes+=event_sizes[(*n)++];
    put(&out,*n<event_count,1); put(&out,*n,4); raw(&out,queue,*bytes); return true;
}
static void commit_drain(size_t n, size_t bytes) {
    event_count-=n; queue_len-=bytes; queue_cost-=bytes*4+n*768;
    if (event_count) { memmove(queue,queue+bytes,queue_len); memmove(event_sizes,event_sizes+n,event_count*sizeof *event_sizes); }
}
static bool advance(void) {
    if (epoch==UINT64_MAX) return failure(BAD_EPOCH);
    ++epoch; causal_len=queue_len; causal_cost=queue_cost; causal_count=event_count; return true;
}
static bool matches(const Probe *p, uint64_t goal) { return p->mode || p->id==goal; }
static bool watch_events(Registers *r, unsigned fired, uint64_t goal, uint64_t *hit) {
    for (unsigned i=0;i<4;++i) if ((fired>>i&1) && hw[i]) {
        Probe *p=&probes[hw[i]-1]; unsigned char now[8];
        bool captured=p->delta && read_mem(p->addr,now,p->size)==p->size;
        Bytes b=emit(p,WATCH_HIT,r->gp.rip); put(&b,p->addr,8); put(&b,p->size,8); put(&b,p->kind,1);
        put(&b,captured,1);
        if (captured) { blob(&b,p->old,p->size); blob(&b,now,p->size); memcpy(p->old,now,p->size); }
        if (!enqueue(b)) return false;
        if (p->delta && !captured && !omission(p,r->gp.rip,1,p->addr,p->size)) return false;
        if (p->regs) {
            if (!extra_regs(r,p->regs)) return false;
            Bytes b=emit(p,REG_CAPTURE,r->gp.rip); reg_map(&b,r,p->regs,true); if (!enqueue(b)) return false;
        }
        if (!slices(p,r,r->gp.rip)) return false;
        if (p->id==goal || (!*hit && matches(p,goal))) *hit=p->id;
    }
    return true;
}
/* A process-tree or image change invalidates this single-image session.
 * Don't report an observer limitation as a completed guest fault. */
static bool unsupported_stop(void) {
    fprintf(stderr,"runtime adapter: unsupported process stop; observation incomplete\n");
    session_poisoned=true; terminal=FAULT;
    return failure(REMOTE_IO);
}
/* A delivery stop is not completion of the instruction being observed.
 * Return to the run loop first so any displaced breakpoint is rearmed
 * before entering a guest handler. */
static bool resume(bool step, Registers *r, unsigned *watched) {
    int status; *watched=0;
    int deliver=pending_signal;
    if (ptrace(step ? PTRACE_SINGLESTEP : PTRACE_CONT,child,0,(void *)(uintptr_t)deliver)<0) return failure(REMOTE_IO);
    pending_signal=0;
    if (!wait_child(&status)) return failure(REMOTE_IO);
    if (WIFEXITED(status) || WIFSIGNALED(status)) {
        child=0; terminal=WIFEXITED(status) ? EXITED : FAULT;
        terminal_code=WIFEXITED(status) ? WEXITSTATUS(status) : WTERMSIG(status); return true;
    }
    if (!get_regs(r,0)) return false;
    last_pc=r->gp.rip;
    if (!WIFSTOPPED(status) || (unsigned)status>>16) return unsupported_stop();
    siginfo_t info;
    if (ptrace(PTRACE_GETSIGINFO,child,0,&info)<0) return unsupported_stop();
    if (WSTOPSIG(status)!=SIGTRAP) {
        pending_signal=WSTOPSIG(status);
        return true;
    }
    long dr6=peek(PTRACE_PEEKUSER,debug_offset(6));
    if (errno || !poke(PTRACE_POKEUSER,debug_offset(6),0)) return failure(REMOTE_IO);
    *watched=(unsigned)dr6&15;
    if (info.si_code==TRAP_BRKPT || info.si_code==SI_KERNEL) {
        if (!r->gp.rip || !find_point(r->gp.rip-1)) {
            /* Linux reports TRAP_BRKPT on single-step across syscall. */
            if (step && info.si_code==TRAP_BRKPT) return true;
            pending_signal=SIGTRAP; return true;
        }
        last_pc=--r->gp.rip;
        if (ptrace(PTRACE_SETREGS,child,0,&r->gp)<0) return failure(REMOTE_IO);
    } else if (!*watched && info.si_code!=TRAP_TRACE && info.si_code!=TRAP_HWBKPT) {
        /* Guest-generated traps (including SI_USER and SI_TKILL) belong
         * to the guest handler, not to an observer breakpoint. */
        pending_signal=SIGTRAP;
    }
    return true;
}
static bool run(Bytes *in) {
    unsigned kind=(unsigned)get(in,1), reason=LIMIT; Registers r;
    uint64_t limit=0,goal=0,addr=0,sp=0,hit=0,steps=0; unsigned spreg=0;
    bool check_sp=false, missing=false; Breakpoint *ret=NULL;
    if (kind==0) {
        limit=get(in,8);
        if (limit>STEPS) { value_error(STEP_BUDGET,limit,8); put(&err,STEPS,8); return false; }
    } else if (kind==1) {
        goal=get(in,8); if (!probe(goal)) return value_error(NO_PROBE,goal,8);
    } else if (kind==2 && return_goal.len && in->cap-1==return_goal.len && !memcmp(return_goal.key,in->data+1,return_goal.len)) {
        addr=return_goal.addr; sp=return_goal.min_sp; spreg=return_goal.spreg;
        check_sp=return_goal.check_sp; in->len=in->cap;
    } else if (kind==2) {
        unsigned boundary=(unsigned)get(in,1);
        if (boundary==0) {
            spreg=reg_arg(in); int64_t off=(int64_t)get(in,8); unsigned width=(unsigned)get(in,2), endian=(unsigned)get(in,1);
            if (in->bad || spreg>=16 || !width || width>64 || width%8 || endian>1) return false;
            if (terminal<0) {
                if (!get_regs(&r,0)) return false;
                uint64_t raw_sp=word(&r,spreg), slot;
                if (!relative(raw_sp,off,&slot)) return value_error(BAD_ADDR,raw_sp,8);
                if (!read_pointer(slot,width/8,endian,&addr)) {
                    if (err.data[0]!=NO_MEMORY) return false;
                    err.len=0; missing=true; addr=slot; sp=width/8;
                } else { sp=slot+width/8; check_sp=true; }
            }
        } else if (boundary==1) {
            unsigned reg=reg_arg(in); if (in->bad || reg_width(reg)>64) return false;
            if (terminal<0) { if (!get_regs(&r,UINT64_C(1)<<reg)) return false; addr=word(&r,reg); }
        } else if (boundary==2) { if (!parse_address(in,&addr)) return value_error(BAD_ADDR,addr,8); }
        else return false;
    } else if (kind!=3) return false;
    if (!complete(*in)) return false;
    return_goal.len=0;
    if (terminal<0) {
        if (!get_regs(&r,0)) return false;
        last_pc=r.gp.rip;
        if (kind==2 && !missing) {
            if (in->cap-1>sizeof return_goal.key) return false;
            ret=add_point(addr); if (!ret) return value_error(BAD_ADDR,addr,8);
            return_goal.len=in->cap-1; memcpy(return_goal.key,in->data+1,return_goal.len);
            return_goal.addr=addr; return_goal.spreg=spreg; return_goal.min_sp=sp; return_goal.check_sp=check_sp;
        }
    }
    bool ok=true; capped=false;
    while (terminal<0 && !missing && !capped && (event_limit==EVENTS || event_count<event_limit)) {
        uint64_t pc=r.gp.rip; last_pc=pc;
        if (!pending_signal && ret && pc==addr && (!check_sp || word(&r,spreg)>=sp)) {
            reason=RETURNED; return_goal.len=0; break;
        }
        if (kind==0 && steps==limit) break;
        Breakpoint *point=pending_signal ? NULL : find_point(pc); unsigned watched=0;
        if (point) {
            if (!advance()) { ok=false; break; }
            uint64_t mask=0;
            for (unsigned i=0;i<nprobes;++i) {
                Probe *p=&probes[i];
                if (p->id && p->type!=WATCH && p->addr==pc) mask|=p->regs;
            }
            if (!extra_regs(&r,mask)) { ok=false; break; }
            for (unsigned i=0;i<nprobes && !consumed_exec;++i) {
                Probe *p=&probes[i];
                if (p->id && p->type==EXEC && p->addr==pc) {
                    if (!observe(p,&r,pc,pc,receiver(p,&r))) { ok=false; break; }
                    if (p->id==goal || (!hit && matches(p,goal))) hit=p->id;
                }
            }
            if (!ok || capped) break;
            consumed_exec=true;
            if (hit) break;
            size_t before_len=queue_len, before_cost=queue_cost, before_count=event_count;
            Registers before=r;
            Receiver receivers[PROBES];
            for (unsigned i=0;i<nprobes;++i) {
                Probe *p=&probes[i];
                if (p->id && (p->type==TRANSFER || p->type==CALL) && p->addr==pc) {
                    receivers[i]=receiver(p,&before);
                    if (!slices(p,&before,pc)) { ok=false; break; }
                }
            }
            if (!ok || capped) { consumed_exec=false; break; }
            if (!byte_at(pc,point->byte)) { ok=failure(REMOTE_IO); break; }
            bool resumed=resume(true,&r,&watched);
            if (child && terminal<0 && !byte_at(pc,0xcc)) { ok=failure(REMOTE_IO); break; }
            consumed_exec=false;
            if (!resumed) { ok=false; break; }
            if (pending_signal) {
                queue_len=before_len; queue_cost=before_cost; event_count=before_count;
                continue;
            }
            ++steps;
            if (terminal<0) for (unsigned i=0;i<nprobes;++i) {
                Probe *p=&probes[i];
                if (p->id && (p->type==TRANSFER || p->type==CALL) && p->addr==pc) {
                    if (!observe(p,&before,pc,r.gp.rip,receivers[i])) { ok=false; break; }
                    if (p->id==goal || (!hit && matches(p,goal))) hit=p->id;
                }
            }
        } else {
            consumed_exec=false;
            if (!resume(kind==0,&r,&watched)) { ok=false; break; }
            if (pending_signal) continue;
            if (kind==0) ++steps;
            if (!advance()) { ok=false; break; }
        }
        if (!ok || (terminal<0 && watched && !watch_events(&r,watched,goal,&hit))) { ok=false; break; }
        if (hit) break;
    }
    if (ret && !remove_point(ret)) ok=failure(REMOTE_IO);
    if (!ok) return false;
    if (capped) reason=LIMIT;
    else if (terminal>=0) reason=(unsigned)terminal;
    else if (missing) reason=MISSING;
    else if (hit) reason=FIRED;
    location(&out,last_pc); put(&out,epoch,8); put(&out,reason,1);
    if (reason==FIRED) put(&out,hit,8);
    if (reason==RETURNED) location(&out,addr);
    if (reason==EXITED) put(&out,(unsigned)terminal_code,4);
    if (reason==FAULT) { put(&out,2,1); put(&out,4,1); put(&out,(unsigned)terminal_code,4); }
    if (reason==MISSING) { put(&out,addr,8); put(&out,sp,8); }
    put(&out,steps,8); return true;
}

static bool hello(Bytes *in, int fd, char **argv) {
    unsigned arch=(unsigned)get(in,1); const unsigned char *expected=take(in,20); uint64_t static_base=get(in,8);
    if (!complete(*in)) return false;
    if (arch!=1) { value_error(1,arch,1); put(&err,1,1); return false; }
    if (memcmp(expected,digest,20)) { failure(2); raw(&err,expected,20); raw(&err,digest,20); return false; }
    if (static_base) { value_error(3,static_base,8); put(&err,0,8); return false; }
    if (!image(fd,argv)) { fprintf(stderr,"runtime adapter: could not start or verify ELF64 placement\n"); return failure(REMOTE_IO); }
    put(&out,1,1); raw(&out,digest,20); put(&out,0,8); put(&out,base,8); put(&out,nloads,4);
    for (unsigned i=0;i<nloads;++i) { put(&out,loads[i].start,8); put(&out,loads[i].end-loads[i].start,8); }
    put(&out,1|2|8,2); return true;
}
int main(int argc, char **argv) {
    if (argc<2) { fprintf(stderr,"usage: linux_ptrace_adapter ELF [ARG ...]\n"); return 2; }
    signal(SIGPIPE,SIG_IGN);
    const char *limit=getenv("IRPB_EVENT_LIMIT");
    if (limit) {
        char *end; unsigned long n=strtoul(limit,&end,10);
        if (!*end && n && n<EVENTS) event_limit=(size_t)n;
    }
    int fd=open(argv[1],O_RDONLY|O_CLOEXEC|O_NONBLOCK); struct stat file;
    if (fd<0 || fstat(fd,&file)<0 || !S_ISREG(file.st_mode) || !sha_file(fd)) { fprintf(stderr,"runtime adapter: cannot read ELF\n"); return 1; }
    bool connected=false; int result=0;
    unsigned char h[12];
    while (full_io(STDIN_FILENO,h,1,false)) {
        if (!full_io(STDIN_FILENO,h+1,sizeof h-1,false)) { result=1; break; }
        unsigned tag=h[5]; size_t len=(size_t)decode(h+8,4,false), count=0, bytes=0;
        if (memcmp(h,"IRPB\1",5) || h[6] || h[7] || len>FRAME || tag<HELLO || tag>RELEASE || (tag==HELLO)==connected ||
            !full_io(STDIN_FILENO,request,len,false)) { result=1; break; }
        Bytes in={request,0,len,false};
        out=(Bytes){response,0,sizeof response,false}; err=(Bytes){error,0,sizeof error,false};
        bool ok=false;
        switch (tag) {
        case HELLO: ok=hello(&in,fd,argv+1); connected=ok; break;
        case SNAPSHOT: ok=snapshot(&in); break;
        case INSTALL: ok=install(&in); break;
        case REMOVE: ok=remove_probe(&in); break;
        case RUN: ok=run(&in); break;
        case DRAIN: if (complete(in)) ok=drains(&count,&bytes); break;
        case APPLY: ok=apply(&in); break;
        case CHECKPOINT: case RESTORE: case RELEASE:
            if (len==(tag==CHECKPOINT ? 0U : 8U)) value_error(UNSUPPORTED,2,1);
            break;
        }
        if (peer_closed) break;
        if (!ok && !err.len) value_error(PROTOCOL,in.bad ? 5 : 7,1);
        if (!frame(ok ? tag|0x80 : 0xff,ok ? out : err)) { result=1; break; }
        if (!connected || session_poisoned) { result=1; break; }
        if (ok && tag==DRAIN) commit_drain(count,bytes);
    }
    cleanup(); close(fd); if (wake_fd>=0) close(wake_fd); return result;
}
