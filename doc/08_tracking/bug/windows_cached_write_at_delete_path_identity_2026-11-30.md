# Cached positional writer survives deletion through a different Windows path spelling

- Status: LLVM pure-Simple caller fix FIXED & VERIFIED (2026-12-18); general Rust runtime `rt_file_write_text_at` alias-cache invalidation remains open as runtime-provider debt (no Rust rebuild here).
- Observed run: `46283216648`, Windows job `141409878905`.
- Compiler/source lineage: source `ba013003bcf6ad916858618a6ff999c25756990f`,
  resumed P1 from run `46277136227`, then attempted P2.
- Actual P1: 95,352,832 bytes, SHA256
  `67fb74b9e091cf2fd56e72ea500da67c86cbb10c654c169d0ad984cb428211aa`.

## Actual failure and provider proof

The retained compiler log completes its first legacy IR/object write using
`C:\Users\RUNNER~1\AppData\Local\Temp/simple_llvm_3556.ll`. The next write
uses exactly that path, returns to the caller, and reports `write-failed` for
`lib.common.io.types`. The previous caller ignored the positional writer's
return value and tested only whether the path existed. No native return code,
IR byte extent, errno, or Windows error code was captured at that boundary.

Four modules were marked FAILED in the same batch with identical timestamps.
They do not establish four independent causes. Normal resource policy admitted
one serial worker; measured peak commit was 5,855,436 KiB. No memory refusal or
native AV was identified. Worker stderr's middle was truncated and its full
372,857-byte TEMP spill was not retained; no missing contents are inferred.

Read-only disassembly of that exact P1 proves these exported bindings:

- `rt_file_write_text_at`, `0x1400e21da`: Rust tagged text decoding,
  `invalidate_read_mmap_caches`, then `WRITE_AT_CACHE.with`.
- `rt_file_delete`, `0x1400dfd18`: jumps to Rust `rt_file_remove` at
  `0x1400e1aea`, which invokes `invalidate_file_caches` before removal.
- `rt_file_write_text`, `0x1400e211b`: existing capability check,
  `invalidate_file_caches`, then `std::fs::write`.

This is binary provider identification, not execution of a Rust seed as a test
runtime. The C runtime has different positional-write lifetime semantics and
must not be assumed to own these P1 symbols.

## Concrete source-level identity defect

`src/compiler/70.backend/backend/llvm_backend_tools.spl` constructs PID-only
IR/bitcode/object paths by appending `/simple_llvm_<pid>` to `_get_temp_dir()`.
The observed Windows directory already contains backslashes. Its bootstrap
writer passes this mixed spelling directly to `rt_file_write_text_at`.
Bootstrap success cleanup deliberately retains intermediates. The next
`compile_ir_to_object` call first deletes the existing IR path as stale, then
calls the positional writer again. That pre-write deletion is the relevant
invalidation boundary in this trace, rather than successful-call cleanup.

`src/lib/nogc_sync_mut/io_runtime.spl::file_delete` instead calls
`rt_file_delete(host_path_native(path))`. The Windows path owner changes the
separators to backslashes before deletion. Thus the same physical file has two
different text keys at the write and invalidation boundaries.

In owned Rust source
`src/compiler_rust/runtime/src/value/sffi/file_io/file_ops.rs`:

1. `rt_file_write_text_at` retains `WriteAtCache { path, file, position }` and
   reopens only when `cached.path.as_str() != path`.
2. `invalidate_file_caches` clears that cache only when the supplied path text
   equals its stored path text. It does not normalize Windows aliases.
3. Cleanup through the normalized spelling therefore does not invalidate the
   cached mixed-spelling descriptor. Reusing the original write spelling can
   reuse a descriptor whose physical file has been removed.

This is a real source-level cache identity defect and matches the observed
first-write/second-write trace. The precise runtime failure has not yet been
reproduced by an authorized focused native probe. In particular, the ignored
writer return prevents claiming that the second call successfully wrote bytes
to an unlinked handle rather than returning an I/O error.

## Scoped LLVM caller repair and contracts

The candidate uses the existing one-shot
`std.nogc_sync_mut.sffi.io.file_write` facade with a normalized native path.
Rust implements it with `std::fs::write`; the C twin uses `fopen("wb")`,
`fwrite`, and `fclose`, returning whether the complete byte extent was written.
Neither retains a positional descriptor. This is a synchronous temporary-file
write, not an atomic publication or an fsync/durability promise. The C twin
does not expose `fclose` failure separately.

The ordinary `std.io_runtime.file_write` has a 16 MiB text-session ceiling;
LLVM IR can exceed it. The existing uncapped full-text SFFI facade avoids
introducing that ceiling or another copy into a byte array. No new FFI entry,
provider, backend, fallback, resource override, or cache key is introduced.

The pure-Simple helper checks the actual boolean return and post-close file
size against the expected UTF-8 byte extent. Its error records those values
and the normalized path. Existing `TextIoError` wrappers cannot supply an OS
error the underlying boolean provider never returned; none is invented.

This repairs LLVM's caller ownership without claiming the runtime's general
alias-aware positional cache invalidation is fixed. PID-only direct artifact
names are also not made safe for concurrent calls in one process by this fix;
the observed direct calls were sequential. The existing object-pool private
staging and publication gates remain intact.

## Evidence and pending regressions

Preserved outside the new sparse source lane, relative to
`C:/dev/lanes/phase4-tools-20261129/`:

```text
build/phase4-ladder-p2/advance-46283216648/terminal-summary.sdn
build/phase4-ladder-p2/advance-46283216648/decoded-job.log
build/phase4-ladder-p2/advance-46283216648/artifacts/
build/phase4-ladder-p2/advance-46283216648/ir-write-investigation/p1-provider-disassembly.txt
```

`test/01_unit/compiler/backend/llvm_ir_publication_reuse_spec.spl` contains
real filesystem checks for truncating reuse, mixed host spelling plus
normalized deletion and recreation, empty-file creation, missing-parent and
directory failures, UTF-8 byte extent, and payloads exceeding 16 MiB. These
specs are authored but UNRUN. They use the actual publication owner and never
mock a successful write.

A future bootstrap diagnostic must separately identify its actual linked
runtime providers before using it as evidence for this Rust positional-cache
defect. A fixture that silently links the uncached C twin is not a red/green
reproduction of that defect. The exact P1 can be used only in its authorized
bootstrap role; it does not satisfy the formal Phase3 producer floor. No
bootstrap build, dispatch, seed repeat, or native check was authorized here.

## Verification & Sibling Emitter Closure (2026-12-18, Windows host)

- Extended `llvm_write_ir_file_v1` adoption from `llvm_backend_tools.spl` to sibling LLVM IR writers in `src/compiler/70.backend/backend/backend_helpers.spl` (`_llvm_module_ir_to_path_body_v1`) and `src/compiler/70.backend/backend/llvm_backend.spl` (`opt_ir_path` + `host_path_native(opt_out_path)`), exported `llvm_write_ir_file_v1`, and updated `test/01_unit/compiler/backend/llvm_codegen_pool_ir_scope_source_contract_test.shs`.
- Verified `test/01_unit/compiler/backend/llvm_ir_publication_reuse_spec.spl --mode=interpreter` (**9 passed, 0 failed**, `exit 0`), `test/01_unit/compiler/backend/llvm_object_path_bootstrap_io_scope_spec.spl --mode=interpreter` (**2 passed, 0 failed**, `exit 0`), and `llvm_codegen_pool_ir_scope_source_contract_test.shs` (**PASS**).
- Note: unrelated spec `test/01_unit/compiler/backend/llvm_object_path_republish_over_stale_destination_spec.spl` fails (1/3) on pre-existing `replace_existing` source-string drift in `llvm_backend_tools.spl:1049`.
