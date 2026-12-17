# Native println of an untyped recv() result prints a value handle

Status: OPEN (P4)

Found 2026-12-17 (closeout1-l6-native). Seen once on Linux x86-64 under
`native-build --backend=llvm`. With a channel carrying `7`, a program
doing `val v = ch.recv()` then `println(v)` printed `<value:0x7>`; the
interpreter prints `7`. A typed local, or an unwrap, prints correctly.

The owner is not yet located: either Option-to-text formatting in the native
runtime, or the println lowering of an erased Option.

Needs: a fixture under test/01_unit/compiler/codegen/fixtures and a native
spec that compares the output with the interpreter's.
