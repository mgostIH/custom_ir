# Demo 05: Check executable bytes at a GDB stop

`examples/run_all.sh` starts [demo 04's program](../04_live_dynamic_loop/demo.c)
under `qemu-x86_64 -g PORT`. `custom-ir runtime probe` talks to
`ir-gdb-adapter` over IRPB v8. The adapter speaks GDB RSP to QEMU on loopback.

Compare the two probe results. At a stop, the adapter can match executable
bytes against the local ELF (`verified_at_stop`). After exit, it cannot reread
memory. The result is `unverified`; a prior match does not cover the interval.

Run `REQUIRE_ALL=1 ./examples/run_all.sh` from the repository root to reject
skips when the GDB adapter or QEMU is missing.
