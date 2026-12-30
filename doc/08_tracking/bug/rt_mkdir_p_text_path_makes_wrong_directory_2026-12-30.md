# A native program that calls rt_mkdir_p makes a directory with a wrong name

- **Id:** rt_mkdir_p_text_path_makes_wrong_directory_2026-12-30
- **Severity:** P2
- **Status:** verification_pending (fixed in source)

`rt_mkdir_p` has another argument shape in each runtime: pointer and length in Rust, a C string in C, one text object in
simple_core. The compilers pass the text object, so the C runtime reads the object as a C string: it makes an empty
directory named after the first bytes of the object ("RTS") in the current directory and returns true.

Effect: a natively built test runner never saved its dependency graph (`src/app/test_dep_graph_shared.spl`): "saved false"
and a stray `RTS` before, "saved true" and no stray directory after (linux aarch64).

Repair: every Simple caller uses `std.io_runtime.mkdir_p`, which calls `rt_dir_create_all`. That one takes pointer and length in all
three runtimes and returns false when a part of the path cannot be made. The unused private `mkdir_p` of
`std.nogc_sync_mut.sffi.host` is removed. No Simple code declares `rt_mkdir_p` any more; the runtime functions are still
there (`runtime_native.c`, `runtime.h`, `runtime_alloc_observer.c` row 669, `simple_core/core_fs.spl`, `file_io/directory.rs`,
the interpreter's table in `interpreter_extern/mod.rs`, `runtime_symbols.rs`).
