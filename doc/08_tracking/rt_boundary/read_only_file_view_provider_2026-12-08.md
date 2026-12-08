# Read-only file view runtime provider classification

Status: classified provider, 2026-12-08.

`src/lib/nogc_sync_mut/io/read_only_file_view.spl` owns the descriptor-pinned
no-follow `openat` and persistent `MAP_SHARED` read-only file mapping ABI
(`rt_file_view_*`, implemented in C `src/runtime/runtime_file_view.c` and Rust
`src/compiler_rust/runtime/src/file_view.rs`). These host OS descriptor and
memory-mapping primitives have no lower Pure Simple host implementation.

All `extern fn rt_file_view_*` bindings stay private inside this provider
module; product consumers import only the typed `ReadOnlyFileViewV1` and
`PersistentMappedFileViewV1` `Result` wrappers.
