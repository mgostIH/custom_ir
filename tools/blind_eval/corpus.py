"""Build and validate the physically separated 12-family stripped-binary blind corpus.

Every positive agreement check and every negative discrepancy check executes the
EXACT `0o400` stripped public ELF64 images directly via a private single-process
ELF `PT_LOAD` loader (compiled into a temporary directory and deleted before
returning). Zero unstripped objects are used for verification.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import random
import re
import secrets
import shutil
import subprocess
import tempfile

from tools.blind_harness.adjudicate import (
    CorpusValidationError,
    _check_subject_images,
    _immutable_snapshots,
    materialize_public_package,
    validate_corpus_partitions,
    validate_negative_twin,
)
from tools.blind_harness.files import ancestors_safe, kernel_overflow_uid
from tools.blind_harness.schema import (
    EvaluationBinding,
    ExpectedOutcome,
    GroundTruth,
    IncompleteReason,
    PositiveGroundTruth,
    PrivateWitness,
    PublicTask,
    ReplayResult,
    SubjectDescriptor,
    Track,
)
from tools.blind_harness.strip import strip_nonsemantic

from .families import FAMILIES, FamilySpec


# All 12 synthetic single-function kernels enforce disjoint `in`/`out` via `restrict`.
ENV_POLICY = "sysv_flat_ram_disjoint_io_v1"
ADDR_GUARD_POLICY = "canonical48_no_overread_v1"
LIFTING_POLICY = "x86_64_fixed_fetch_v1"
SUPPORTED_FRAGMENT = "x86_64_sse_ssse3_scalar_v1"
MEMORY_MODEL = "flat_byte_ram_disjoint_io_v1"
CONTRACT_VERSION = "w7_disjoint_io_v2"
CORPUS_MARKER = ".blind_eval_corpus_v2"
OBSERVATION_NAME = "RAX,out[0..64];initial_out=shared_arbitrary:v2"
OBSERVATION_DIGEST = hashlib.sha256(OBSERVATION_NAME.encode("ascii")).hexdigest()

# These are experiments, not restrictions on the quantified initial output.
# All three values are different at *each* position, including positions 0 and 63.
OUT_FILLS = (b"\xa5" * 64, b"\x5a" * 64, bytes(range(64)))
REPLAY_POLICY = {
    "initial_out_hex": [fill.hex() for fill in OUT_FILLS],
    "logical_min_divergences": 1,
    "robust_min_divergences": 2,
}

# Full 2x2 compiler x optimization matrix; honestly labeled "controlled" because all
# kernels share the synthetic freestanding single-function ABI (no uncurated real binaries).
_CONFIGS: tuple[tuple[str, str, str, str], ...] = (
    ("gcc", "-O2", "controlled", "pos"),
    ("gcc", "-O3", "controlled", "pos"),
    ("clang", "-O2", "controlled", "pos"),
    ("clang", "-O3", "controlled", "pos"),
    ("gcc", "-O2", "controlled", "neg"),
    ("gcc", "-O3", "controlled", "neg"),
    ("clang", "-O2", "controlled", "neg"),
    ("clang", "-O3", "controlled", "neg"),
)

_ELF_LOADER_C = """\
#define _GNU_SOURCE
#include <elf.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

typedef uint64_t (*entry_fn)(const uint8_t *, uint64_t, uint8_t *);

static int hexval(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

int main(int argc, char **argv) {
    if (argc != 5 || strlen(argv[4]) != 128) return 2;
    const char *elf_path = argv[1];
    const char *hex = argv[2];
    uint64_t entry = strtoull(argv[3], NULL, 16);
    int fd = open(elf_path, O_RDONLY | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0) return 3;
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || (st.st_mode & 0777) != 0400 ||
        st.st_size < (off_t)sizeof(Elf64_Ehdr)) { close(fd); return 3; }
    size_t fsz = (size_t)st.st_size;
    uint8_t *img = (uint8_t *)malloc(fsz);
    if (!img) { close(fd); return 3; }
    ssize_t got = 0;
    while ((size_t)got < fsz) {
        ssize_t n = read(fd, img + got, fsz - (size_t)got);
        if (n <= 0) { free(img); close(fd); return 3; }
        got += n;
    }
    close(fd);
    Elf64_Ehdr eh;
    memcpy(&eh, img, sizeof(eh));
    if (memcmp(eh.e_ident, ELFMAG, SELFMAG) != 0 || eh.e_ident[EI_CLASS] != ELFCLASS64 ||
        eh.e_ident[EI_DATA] != ELFDATA2LSB || eh.e_type != ET_EXEC || eh.e_machine != EM_X86_64 ||
        eh.e_entry != entry || eh.e_phentsize < sizeof(Elf64_Phdr) || eh.e_phoff > fsz ||
        (size_t)eh.e_phnum > (fsz - eh.e_phoff) / eh.e_phentsize) {
        free(img);
        return 4;
    }
    long pgsz = sysconf(_SC_PAGESIZE);
    if (pgsz <= 0) { free(img); return 4; }
    uint64_t pmask = (uint64_t)pgsz - 1u;
    uint64_t min_page = UINT64_MAX, max_page = 0u;
    int saw_load = 0;
    int entry_ok = 0;
    for (uint16_t i = 0; i < eh.e_phnum; ++i) {
        Elf64_Phdr ph;
        memcpy(&ph, img + eh.e_phoff + (size_t)i * eh.e_phentsize, sizeof(ph));
        if (ph.p_type != PT_LOAD) continue;
        if (ph.p_offset > fsz || ph.p_filesz > fsz - ph.p_offset || ph.p_memsz < ph.p_filesz ||
            ph.p_vaddr > UINT64_MAX - ph.p_memsz) {
            free(img);
            return 5;
        }
        uint64_t seg_end_raw = ph.p_vaddr + ph.p_memsz;
        if (seg_end_raw > UINT64_MAX - pmask) { free(img); return 5; }
        uint64_t seg_start = ph.p_vaddr & ~pmask;
        uint64_t seg_end = (seg_end_raw + pmask) & ~pmask;
        if (seg_end <= seg_start) { free(img); return 5; }
        if ((ph.p_flags & PF_X) && entry >= ph.p_vaddr && entry - ph.p_vaddr < ph.p_filesz) {
            entry_ok = 1;
        }
        if (seg_start < min_page) min_page = seg_start;
        if (seg_end > max_page) max_page = seg_end;
        saw_load = 1;
    }
    if (!saw_load || !entry_ok || max_page <= min_page) { free(img); return 5; }
    void *mapped = mmap((void *)min_page, (size_t)(max_page - min_page), PROT_READ | PROT_WRITE,
                        MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
    if (mapped == MAP_FAILED) {
        fprintf(stderr, "mmap(%p, 0x%llx): ", (void *)min_page, (unsigned long long)(max_page - min_page));
        perror("failed");
        free(img);
        return 6;
    }
    size_t npages = (size_t)((max_page - min_page) / (uint64_t)pgsz);
    uint8_t *page_prot = (uint8_t *)calloc(npages, 1);
    if (!page_prot) { free(img); return 6; }
    for (uint16_t i = 0; i < eh.e_phnum; ++i) {
        Elf64_Phdr ph;
        memcpy(&ph, img + eh.e_phoff + (size_t)i * eh.e_phentsize, sizeof(ph));
        if (ph.p_type != PT_LOAD) continue;
        memcpy((uint8_t *)mapped + (ph.p_vaddr - min_page), img + ph.p_offset, (size_t)ph.p_filesz);
        uint8_t prot = 0;
        if (ph.p_flags & PF_R) prot |= PROT_READ;
        if (ph.p_flags & PF_W) prot |= PROT_WRITE;
        if (ph.p_flags & PF_X) prot |= PROT_EXEC;
        uint64_t seg_end = (ph.p_vaddr + ph.p_memsz + pmask) & ~pmask;
        size_t p0 = (size_t)(((ph.p_vaddr & ~pmask) - min_page) / (uint64_t)pgsz);
        size_t p1 = (size_t)((seg_end - min_page) / (uint64_t)pgsz);
        if (p1 < p0 || p1 > npages) { free(page_prot); free(img); return 5; }
        for (size_t p = p0; p < p1; ++p) page_prot[p] |= prot;
    }
    for (size_t p = 0; p < npages; ++p) {
        if (mprotect((uint8_t *)mapped + p * (size_t)pgsz, (size_t)pgsz, page_prot[p]) != 0) {
            perror("mprotect");
            free(page_prot);
            free(img);
            return 7;
        }
    }
    free(page_prot);
    free(img);

    size_t hlen = strlen(hex);
    if ((hlen & 1u) != 0u) return 8;
    size_t len = hlen / 2u;
    uint8_t *in_buf = (uint8_t *)malloc(len == 0 ? 1 : len);
    if (!in_buf) return 8;
    for (size_t i = 0; i < len; ++i) {
        int hi = hexval(hex[2 * i]), lo = hexval(hex[2 * i + 1]);
        if (hi < 0 || lo < 0) { free(in_buf); return 8; }
        in_buf[i] = (uint8_t)((hi << 4) | lo);
    }
    uint8_t out_buf[64];
    for (size_t i = 0; i < sizeof(out_buf); ++i) {
        int hi = hexval(argv[4][2 * i]), lo = hexval(argv[4][2 * i + 1]);
        if (hi < 0 || lo < 0) { free(in_buf); return 8; }
        out_buf[i] = (uint8_t)((hi << 4) | lo);
    }
    entry_fn fn = (entry_fn)(uintptr_t)entry;
    uint64_t ret = fn(in_buf, (uint64_t)len, out_buf);
    free(in_buf);
    printf("%016llx ", (unsigned long long)ret);
    for (size_t i = 0; i < 64; ++i) printf("%02x", out_buf[i]);
    putchar('\\n');
    return 0;
}
"""


@dataclass(frozen=True)
class CorpusTask:
    task: PublicTask
    truth: GroundTruth
    public_dir: Path


@dataclass(frozen=True)
class BuiltCorpus:
    root: Path
    public_root: Path
    private_root: Path
    tasks: tuple[CorpusTask, ...]
    manifest_sha256: str


def _sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _opaque_task_id(salt: str, seed: str) -> str:
    return "task-" + hashlib.sha256(f"{salt}:{seed}".encode("utf-8")).hexdigest()[:16]


def _tool_path(name: str) -> str:
    path = shutil.which(name)
    if not path:
        raise RuntimeError(f"required tool {name!r} not found in PATH")
    return path


def _compile_standalone_elf(compiler: str, opt_level: str, src_c: str, out_elf: Path) -> int:
    """Compile a pure single-function freestanding ELF64 at a non-colliding text base."""
    cc = _tool_path(compiler)
    src_path = out_elf.with_suffix(".c")
    src_path.write_text(src_c, encoding="utf-8")
    flags = [
        cc,
        "-std=c11",
        opt_level,
        "-ffreestanding",
        "-nostdlib",
        "-fno-builtin",
        "-fno-stack-protector",
        "-fno-asynchronous-unwind-tables",
        "-fno-pic",
        "-no-pie",
        "-fcf-protection=none",
        "-Wl,-Ttext-segment=0x20000000",
        "-Wl,-e,subject_entry",
        "-Wl,--build-id=none",
    ]
    if compiler == "gcc":
        flags.append("-fno-tree-loop-distribute-patterns")
    flags.extend([str(src_path), "-o", str(out_elf)])
    subprocess.run(flags, check=True, capture_output=True)
    nm = _tool_path("nm")
    nm_res = subprocess.run([nm, str(out_elf)], check=True, capture_output=True, text=True)
    entry_pc: int | None = None
    for line in nm_res.stdout.splitlines():
        parts = line.strip().split()
        if len(parts) == 3 and parts[1] in ("T", "t") and parts[2] == "subject_entry":
            entry_pc = int(parts[0], 16)
            break
    if entry_pc is None:
        raise RuntimeError(f"failed to locate text symbol subject_entry in {out_elf}")
    src_path.unlink(missing_ok=True)
    return entry_pc


def _build_stripped_elf_loader(work: Path) -> Path:
    cc = _tool_path("gcc")
    src = work / "elf_loader.c"
    exe = work / "elf_loader"
    src.write_text(_ELF_LOADER_C, encoding="utf-8")
    subprocess.run(
        [cc, "-std=c11", "-O2", "-no-pie", "-Wl,-Ttext-segment=0x40000000", str(src), "-o", str(exe)],
        check=True,
        capture_output=True,
    )
    return exe


def _exec_stripped_elf_observed(
    loader: Path, elf_path: Path, entry_pc: int, input_hex: str, fill: bytes
) -> tuple[str, str]:
    proc = subprocess.run(
        [str(loader), str(elf_path), input_hex, hex(entry_pc), fill.hex()],
        capture_output=True, text=True, timeout=5,
    )
    if proc.returncode != 0:
        raise CorpusValidationError(
            f"stripped ELF execution failed for {elf_path.name} rc={proc.returncode}: {proc.stderr.strip()}"
        )
    parts = proc.stdout.strip().split()
    if len(parts) != 2 or not re.fullmatch(r"[0-9a-f]{16} [0-9a-f]{128}\n", proc.stdout):
        raise CorpusValidationError(f"malformed loader output for {elf_path.name}")
    return parts[0], parts[1]


def _replay_input(
    loader: Path, paths: tuple[Path, ...], binding: EvaluationBinding, input_hex: str,
) -> ReplayResult:
    """Compare complete outcomes from both bound entries, never a private projection."""
    if (
        binding.contract_version != CONTRACT_VERSION
        or binding.observation_name != OBSERVATION_NAME
        or binding.observation_digest != OBSERVATION_DIGEST
        or binding.environment_policy != ENV_POLICY
        or binding.address_guard_policy != ADDR_GUARD_POLICY
        or binding.lifting_policy != LIFTING_POLICY
        or binding.subject_abis != (ENV_POLICY, ENV_POLICY)
        or binding.subject_memory_models != (MEMORY_MODEL, MEMORY_MODEL)
        or binding.subject_instruction_policies != (LIFTING_POLICY, LIFTING_POLICY)
        or binding.target_arch != "x86_64"
        or binding.supported_fragment != SUPPORTED_FRAGMENT
        or len(paths) != 2
    ):
        return ReplayResult((), 1, IncompleteReason.UNSUPPORTED_ENVIRONMENT)
    # Linux's per-argument limit bounds concrete replay, never the theorem domain.
    if len(input_hex) >= 131072:
        return ReplayResult((), 1, IncompleteReason.REPLAY_BUDGET)
    diverged: list[bool] = []
    work = 0
    try:
        for fill in OUT_FILLS:
            work += 1
            left = _exec_stripped_elf_observed(loader, paths[0], binding.entry_pcs[0], input_hex, fill)
            work += 1
            right = _exec_stripped_elf_observed(loader, paths[1], binding.entry_pcs[1], input_hex, fill)
            diverged.append(left != right)
    except subprocess.TimeoutExpired:
        return ReplayResult(tuple(diverged), work, IncompleteReason.REPLAY_BUDGET)
    except (OSError, CorpusValidationError):
        return ReplayResult(tuple(diverged), work, IncompleteReason.REPLAY_INCONCLUSIVE)
    return ReplayResult(tuple(diverged), work)


def _spec_digest(spec: FamilySpec, salt: str, ref_digest: str) -> str:
    # Salt protects the private family identity. Neither side's polarity nor
    # the particular compiler participates in this semantic commitment.
    statement = {
        "contract_version": CONTRACT_VERSION, "salt": salt, "spec": spec.spec_name,
        "reference_sha256": ref_digest, "observation_sha256": OBSERVATION_DIGEST,
        "min_len": spec.min_len, "max_len": spec.max_len, "requires_total": spec.requires_total,
        "abi": ENV_POLICY, "memory_model": MEMORY_MODEL, "address_guard": ADDR_GUARD_POLICY,
        "lifter": LIFTING_POLICY, "fragment": SUPPORTED_FRAGMENT,
    }
    return _sha256_text(json.dumps(statement, sort_keys=True, separators=(",", ":"), allow_nan=False))


def _verify_no_symbols_or_leaks(
    stripped_elf: Path,
    public_dir: Path,
    spec: FamilySpec,
    extra_roots: tuple[Path, ...],
) -> None:
    nm = _tool_path("nm")
    for flag in ([nm, str(stripped_elf)], [nm, "-D", str(stripped_elf)]):
        res = subprocess.run(flag, check=True, capture_output=True, text=True)
        combined = (res.stdout + "\n" + res.stderr).lower()
        for sym in ("subject_entry", "step2", "cex", "cex2", "tbl"):
            if re.search(rf"\b{re.escape(sym)}\b", combined):
                raise CorpusValidationError(f"stripped ELF leaked symbol {sym!r}: {stripped_elf}")
    raw = stripped_elf.read_bytes().decode("latin1")
    raw_low = raw.lower()
    pub_json = (public_dir / "public_task.json").read_text(encoding="utf-8")
    pub_low = pub_json.lower()
    forbidden_tokens = (
        spec.family_id,
        spec.spec_name,
        spec.mutation_desc,
        spec.disagreement_desc,
        "subject_entry",
        "step2",
        "gcc:",
        "clang version",
    )
    for forbidden in forbidden_tokens:
        tok = forbidden.lower()
        if tok in raw_low:
            raise CorpusValidationError(f"stripped ELF leaked token {forbidden!r}")
        if tok in pub_low:
            raise CorpusValidationError(f"public_task.json leaked token {forbidden!r}")
    for pat in (r"/home/[A-Za-z0-9_.-]+", r"/root/", r"/tmp/"):
        if re.search(pat, pub_json):
            raise CorpusValidationError(f"public_task.json leaked host path pattern {pat!r}")
        if re.search(pat, raw):
            raise CorpusValidationError(f"stripped ELF leaked host path pattern {pat!r}")
    for root in extra_roots:
        rs = str(root).lower()
        if rs and rs in pub_low:
            raise CorpusValidationError(f"public_task.json leaked root path {root}")


def _validate_target_path_before_create(path: Path, label: str) -> Path:
    """Reject `..` and symlink components before creating `path`, without `.resolve()`."""
    if ".." in path.parts:
        raise CorpusValidationError(f"refusing parent-traversal component in {label}: {path}")
    abs_path = path if path.is_absolute() else (Path.cwd() / path)
    uid = os.geteuid()
    overflow_uid = kernel_overflow_uid()
    for node in (abs_path, *abs_path.parents):
        if node.is_symlink():
            raise CorpusValidationError(f"refusing symlink component in {label}: {node}")
    probe = abs_path
    while not probe.exists():
        if probe.parent == probe:
            raise CorpusValidationError(f"no existing ancestor for {label}: {path}")
        probe = probe.parent
    if not ancestors_safe(probe, uid, overflow_uid):
        raise CorpusValidationError(f"refusing untrusted ancestor chain for {label}: {probe}")
    return abs_path


def _safe_reset_corpus_root(output_root: Path) -> Path:
    abs_root = _validate_target_path_before_create(output_root, "output_root")
    if abs_root.exists():
        if not abs_root.is_dir():
            raise CorpusValidationError(f"refusing non-directory output_root {abs_root}")
        marker = abs_root / CORPUS_MARKER
        if any(abs_root.iterdir()) and (marker.is_symlink() or not marker.is_file()):
            raise CorpusValidationError(
                f"refusing to wipe non-empty output_root without {CORPUS_MARKER}: {abs_root}"
            )
        shutil.rmtree(abs_root)
    abs_root.mkdir(mode=0o700, parents=True, exist_ok=True)
    if not ancestors_safe(abs_root, os.geteuid(), kernel_overflow_uid()):
        raise CorpusValidationError(f"refusing untrusted output_root {abs_root}")
    (abs_root / CORPUS_MARKER).write_text("blind-eval-corpus-v2\n", encoding="utf-8")
    return abs_root


def build_corpus(
    output_root: Path,
    *,
    families: tuple[FamilySpec, ...] = FAMILIES,
    configs: tuple[tuple[str, str, str, str], ...] = _CONFIGS,
    salt: str | None = None,
) -> BuiltCorpus:
    """Compile, strip, verify by executing immutable 0o400 stripped ELF snapshots."""
    abs_root = _safe_reset_corpus_root(output_root)
    # Require objcopy so `.comment` compiler banners are guaranteed removed.
    _tool_path("objcopy")
    # Default to a fresh CSPRNG salt so public task IDs, names, and order never reveal labels.
    effective_salt = secrets.token_hex(16) if salt is None else salt
    public_root = abs_root / "public"
    private_root = abs_root / "private"
    public_root.mkdir(mode=0o700, parents=True)
    private_root.mkdir(mode=0o700, parents=True)

    tasks: list[CorpusTask] = []
    truths: list[GroundTruth] = []
    manifest_rows: list[dict[str, object]] = []
    seen_variant_ids: set[str] = set()
    seen_task_ids: set[str] = set()
    seen_cand_owner: dict[str, tuple[str, str, str]] = {}

    spec_meta: dict[str, tuple[str, str]] = {}
    for spec in families:
        if not spec.positive_inputs_hex:
            raise CorpusValidationError(f"family {spec.family_id} has no positive input vectors")
        for vec_hex in spec.positive_inputs_hex:
            vlen = len(bytes.fromhex(vec_hex))
            if vlen < spec.min_len or (spec.max_len is not None and vlen > spec.max_len):
                raise CorpusValidationError(
                    f"positive vector len={vlen} outside domain [{spec.min_len}, {spec.max_len}] "
                    f"for {spec.family_id}"
                )
        ref_digest = _sha256_text(spec.ref_c)
        spec_meta[spec.family_id] = (_spec_digest(spec, effective_salt, ref_digest), ref_digest)

    plan = [
        (spec, compiler, opt_level, stratum, polarity)
        for spec in families
        for compiler, opt_level, stratum, polarity in configs
    ]
    if salt is None:
        secrets.SystemRandom().shuffle(plan)
    else:
        random.Random(salt).shuffle(plan)

    with tempfile.TemporaryDirectory(prefix="blind-corpus-build-", dir=abs_root) as td:
        build_root = Path(td)
        loader = _build_stripped_elf_loader(build_root)
        for spec, compiler, opt_level, stratum, polarity in plan:
            spec_digest, ref_digest = spec_meta[spec.family_id]
            variant_id = f"{spec.family_id}_{compiler}_{opt_level.lstrip('-')}_{stratum}_{polarity}"
            with tempfile.TemporaryDirectory(dir=build_root) as variant_tmp:
                if variant_id in seen_variant_ids:
                    raise CorpusValidationError(f"duplicate variant_id {variant_id!r}")
                seen_variant_ids.add(variant_id)
                if salt is None:
                    task_id = f"task-{secrets.token_hex(8)}"
                    while task_id in seen_task_ids:
                        task_id = f"task-{secrets.token_hex(8)}"
                else:
                    task_id = _opaque_task_id(effective_salt, variant_id)
                seen_task_ids.add(task_id)
                cand_c = spec.pos_c if polarity == "pos" else spec.neg_c
                expected = (
                    ExpectedOutcome.EQUIVALENT if polarity == "pos" else ExpectedOutcome.DIFFERENT
                )

                elf_dir = Path(variant_tmp)
                raw_ref = elf_dir / "ref.elf"
                raw_cand = elf_dir / "cand.elf"
                ref_pc = _compile_standalone_elf(compiler, opt_level, spec.ref_c, raw_ref)
                cand_pc = _compile_standalone_elf(compiler, opt_level, cand_c, raw_cand)

                strip_dir = elf_dir / "stripped"
                res_ref = strip_nonsemantic(raw_ref, strip_dir)
                res_cand = strip_nonsemantic(raw_cand, strip_dir)
                if not res_ref.stripped_with_tools or not res_cand.stripped_with_tools:
                    raise CorpusValidationError(f"expected tool-stripped ELFs for {variant_id}")
                if res_ref.sha256 == res_cand.sha256:
                    raise CorpusValidationError(
                        f"identical stripped ELF hashes for distinct variants in {variant_id}"
                    )
                owner_key = (spec.family_id, polarity, variant_id)
                prior_cand = seen_cand_owner.get(res_cand.sha256)
                if prior_cand is not None and (prior_cand[0], prior_cand[1]) != (
                    spec.family_id,
                    polarity,
                ):
                    raise CorpusValidationError(
                        f"stripped candidate ELF hash collided across distinct semantics/polarity: "
                        f"{prior_cand[2]} and {variant_id}"
                    )
                seen_cand_owner.setdefault(res_cand.sha256, owner_key)

                public_spec_name = f"spec-{hashlib.sha256(f'{effective_salt}:{task_id}:spec'.encode()).hexdigest()[:12]}"
                subj_ref = SubjectDescriptor(
                    role="reference",
                    image_filename=res_ref.image_filename,
                    image_sha256=res_ref.sha256,
                    entry_pc=ref_pc,
                    abi=ENV_POLICY,
                    instruction_policy=LIFTING_POLICY,
                    memory_model=MEMORY_MODEL,
                    address_guard_policy=ADDR_GUARD_POLICY,
                )
                subj_cand = SubjectDescriptor(
                    role="candidate",
                    image_filename=res_cand.image_filename,
                    image_sha256=res_cand.sha256,
                    entry_pc=cand_pc,
                    abi=ENV_POLICY,
                    instruction_policy=LIFTING_POLICY,
                    memory_model=MEMORY_MODEL,
                    address_guard_policy=ADDR_GUARD_POLICY,
                )
                binding = EvaluationBinding(
                    task_id=task_id,
                    contract_version=CONTRACT_VERSION,
                    track=Track.SUPPLIED_ENTRY,
                    subject_sha256s=(res_ref.sha256, res_cand.sha256),
                    entry_pcs=(ref_pc, cand_pc),
                    subject_abis=(ENV_POLICY, ENV_POLICY),
                    subject_instruction_policies=(LIFTING_POLICY, LIFTING_POLICY),
                    subject_memory_models=(MEMORY_MODEL, MEMORY_MODEL),
                    target_arch="x86_64",
                    requested_domain_min_len=spec.min_len,
                    requested_domain_max_len=spec.max_len,
                    observation_digest=OBSERVATION_DIGEST,
                    observation_name=OBSERVATION_NAME,
                    spec_name=public_spec_name,
                    spec_digest=spec_digest,
                    requires_total=spec.requires_total,
                    environment_policy=ENV_POLICY,
                    address_guard_policy=ADDR_GUARD_POLICY,
                    lifting_policy=LIFTING_POLICY,
                    supported_fragment=SUPPORTED_FRAGMENT,
                )
                pub_task = PublicTask(
                    task_id=task_id,
                    track=Track.SUPPLIED_ENTRY,
                    subjects=(subj_ref, subj_cand),
                    binding=binding,
                    max_wall_seconds=30.0,
                    max_work_units=1_000_000,
                )
                witnesses: tuple[PrivateWitness, ...] = ()
                if expected == ExpectedOutcome.DIFFERENT:
                    witnesses = (
                        PrivateWitness(
                            input_bytes_hex=spec.negative_witness_hex,
                            environment_choices=(("environment_policy", ENV_POLICY),),
                            expected_disagreement=spec.disagreement_desc,
                        ),
                    )
                truth = GroundTruth(
                    task_id=task_id,
                    implementation_family=spec.family_id,
                    variant_id=variant_id,
                    partition=spec.partition,
                    compiler=compiler,
                    opt_level=opt_level,
                    stratum=stratum,
                    expected=expected,
                    positive_confidence=(
                        PositiveGroundTruth.DIFFERENTIALLY_SUPPORTED
                        if expected == ExpectedOutcome.EQUIVALENT
                        else None
                    ),
                    reference_digest=ref_digest,
                    known_differences=witnesses,
                    mutation=(spec.mutation_desc if expected == ExpectedOutcome.DIFFERENT else None),
                )

                pub_dir = public_root / task_id
                materialize_public_package(
                    pub_task,
                    {
                        res_ref.sha256: res_ref.output_path,
                        res_cand.sha256: res_cand.output_path,
                    },
                    pub_dir,
                )
                _verify_no_symbols_or_leaks(
                    pub_dir / res_ref.image_filename, pub_dir, spec, (abs_root, private_root)
                )
                _verify_no_symbols_or_leaks(
                    pub_dir / res_cand.image_filename, pub_dir, spec, (abs_root, private_root)
                )

                # Verify directly by executing immutable 0o400 hash-verified snapshots
                # of the stripped public ELF64 images for BOTH polarities.
                retained: tuple[ReplayResult, ...] = ()
                if expected == ExpectedOutcome.EQUIVALENT:
                    snapshots, _, img_err = _check_subject_images(pub_task, pub_dir)
                    if img_err is not None:
                        raise CorpusValidationError(f"positive pair {variant_id}: {img_err}")

                    with _immutable_snapshots(snapshots, snapshot_parent=build_root) as paths:
                        for vec_hex in spec.positive_inputs_hex:
                            result = _replay_input(loader, paths, binding, vec_hex)
                            if result.failure or result.logical_difference:
                                raise CorpusValidationError(
                                    f"stripped positive pair {variant_id} on {vec_hex}: {result}"
                                )
                else:
                    retained = validate_negative_twin(
                        pub_task, pub_dir, truth,
                        lambda paths, b, w: _replay_input(loader, paths, b, w.input_bytes_hex),
                        snapshot_parent=build_root,
                    )

                tasks.append(CorpusTask(task=pub_task, truth=truth, public_dir=pub_dir))
                truths.append(truth)
                manifest_rows.append(
                    {
                        "task_id": task_id,
                        "variant_id": variant_id,
                        "family": spec.family_id,
                        "spec_name": spec.spec_name,
                        "public_spec_name": public_spec_name,
                        "spec_digest": spec_digest,
                        "observation_name": OBSERVATION_NAME,
                        "observation_digest": OBSERVATION_DIGEST,
                        "domain_min_len": spec.min_len,
                        "domain_max_len": spec.max_len,
                        "requires_total": spec.requires_total,
                        "partition": spec.partition.value,
                        "compiler": compiler,
                        "opt_level": opt_level,
                        "stratum": stratum,
                        "expected": expected.value,
                        "positive_confidence": (
                            truth.positive_confidence.value if truth.positive_confidence else None
                        ),
                        "reference_digest": ref_digest,
                        "mutation": truth.mutation,
                        "known_differences": [
                            {
                                "input_bytes_hex": w.input_bytes_hex,
                                "environment_choices": [list(x) for x in w.environment_choices],
                                "expected_disagreement": w.expected_disagreement,
                                "diverged_by_fill": replay.diverged,
                                "logical_difference": replay.logical_difference,
                                "robust_difference": replay.robust_difference,
                            }
                            for w, replay in zip(witnesses, retained, strict=True)
                        ],
                        "ref_sha256": res_ref.sha256,
                        "cand_sha256": res_cand.sha256,
                        "ref_entry_pc": hex(ref_pc),
                        "cand_entry_pc": hex(cand_pc),
                    }
                )

    validate_corpus_partitions(tuple(truths))
    manifest_text = json.dumps(
        {"schema": "w7_ground_truth_v2", "contract_version": CONTRACT_VERSION,
         "spec_salt": effective_salt, "replay_policy": REPLAY_POLICY, "tasks": manifest_rows},
        indent=2, sort_keys=True, allow_nan=False,
    ) + "\n"
    (private_root / "ground_truth_manifest.json").write_text(manifest_text, encoding="utf-8")
    manifest_sha = hashlib.sha256(manifest_text.encode("utf-8")).hexdigest()

    return BuiltCorpus(
        root=abs_root,
        public_root=public_root,
        private_root=private_root,
        tasks=tuple(tasks),
        manifest_sha256=manifest_sha,
    )
