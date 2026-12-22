# Demo 05: Universal GDB Remote Loop (`ir-gdb-adapter`)

Reuses [`../04_live_dynamic_loop/demo.c`](../04_live_dynamic_loop/demo.c) launched under `qemu-x86_64 -g <port>` and attaches `custom-ir runtime probe --gdb 127.0.0.1:<port>` through the pure-Rust `#![forbid(unsafe_code)]` `ir-gdb-adapter` over IRPB v6.

Run via `examples/run_all.sh`.
