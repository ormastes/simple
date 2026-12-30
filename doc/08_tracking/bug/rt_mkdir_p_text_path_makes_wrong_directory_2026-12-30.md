# A native program that calls rt_mkdir_p makes a directory with a wrong name

- **Id:** rt_mkdir_p_text_path_makes_wrong_directory_2026-12-30
- **Severity:** P2
- **Status:** closed (verified on fresh Stage-2 `S2_V3` `be92862981`, `linux-x86_64`)

`rt_mkdir_p` has another argument shape in each runtime: pointer and length in Rust, a C string in C, one text object in
simple_core. The compilers pass the text object, so the C runtime reads the object as a C string: it makes an empty
directory named after the first bytes of the object ("RTS") in the current directory and returns true.

Effect: a natively built test runner never saved its dependency graph (`src/app/test_dep_graph_shared.spl`): "saved false"
and a stray `RTS` before, "saved true" and no stray directory after (linux aarch64).

Repair: every Simple caller uses `std.io_runtime.mkdir_p`, which calls `rt_dir_create_all`. That one takes pointer and length in all
three runtimes and returns false when a part of the path cannot be made. The unused private `mkdir_p` of
`std.nogc_sync_mut.sffi.host` is removed. No Simple code declares `rt_mkdir_p` any more; the runtime functions are still
there (`runtime_native.c`, `runtime.h`, `simple_core/core_fs.spl`, `file_io/directory.rs`,
the interpreter's table in `interpreter_extern/mod.rs`, `runtime_symbols.rs`).

## Stage-2 Verification (Wave 6A-7, 2026-12-30, `linux-x86_64`)

Built and ran `test/fixtures/native/dep_graph_directory/main.spl` natively via fresh Stage-2 `S2_V3` (`be92862981`, sha256 `5d36def09131bb7b267ec8e75f3e39c2e267f69724b26095f232f9d55ec8365f`) in a fresh temp directory: `BUILD_RC=0`, `RUN_RC=0`, exact stdout `saved true / again true / below a file false false / empty false`, zero stray `RTS` directory. Specs `test_dep_graph_native_directory_spec.spl` (1/1) and `test_dep_graph_spec.spl` (2/2) PASS on `SEED`. Evidence: `doc/08_tracking/evidence/wave6a7_s2v3_tier_a1_2026-12-30.md`.
