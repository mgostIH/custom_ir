# Patch revision loop

The [live patch attestation example](../../crates/ir-sdk/examples/08_live_patch_attestation/main.rs)
applies a revision, reads back the patched bytes, reverts, then checks that code
generation still records the mutation. Restoring the original bytes does not make
pre-patch evidence valid again.

For execution under QEMU, [the live integration test](../../crates/ir-sdk/tests/qemu_patch_live.rs)
requires `ir-gdb-adapter`, `/usr/bin/qemu-x86_64` and `/usr/bin/cc`. Run
[`examples/run_all.sh`](../run_all.sh) from the repository root to exercise the
example and the live test when those prerequisites are available.
