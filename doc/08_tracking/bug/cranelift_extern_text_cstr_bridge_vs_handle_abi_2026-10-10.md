# cranelift-direct extern `text` cstr bridge breaks boxed-handle runtime ABI: `rt_file_write_text_at` returns -1 with zero syscalls (2026-10-10)

Status: FIXED (P1 — `boxed_text_arg_indices` fix landed in `6762abd345f` in `src/compiler/50.mir/text_extern_abi.spl`).

## Symptom

The Stage-2-admitted pure-Simple compiler (cranelift-direct backend, dynload,
`core-c-bootstrap` runtime bundle) compiles
`src/app/cli/bootstrap_reason_planner.spl` fine, and the produced planner
binary accepts the typed reason and all four admission hashes, but exits 2:

    bootstrap-policy-error: receipt-write-failed: <receipt path>

`strace -f -e trace=openat,unlink,unlinkat,write,pwrite64` on the canonical
producer exec line shows `unlinkat(<path>) = -1 ENOENT` (the planner's
`rt_file_remove` of a not-yet-existing file) and then **no openat/fopen and no
write/pwrite for the receipt path at all**. `rt_file_write_text_at` returned -1
without issuing a single syscall.

## Measured root cause

Two ABI conventions exist for runtime entry points taking `text`:

1. **(ptr, len) two-word C ABI** — registered in
   `src/compiler/50.mir/text_extern_abi.spl` (`text_arg_indices`), mirrored in
   `src/compiler_rust/compiler/src/codegen/instr/calls.rs`. The compiler emits
   `rt_string_data` + `rt_string_len` per registered `text` arg. Example that
   WORKS in the same planner binary: `rt_file_remove` (registry row
   `Some([0])`; C ABI `rt_file_remove(path_ptr, path_len)`), proven by the
   observed `unlinkat`.
2. **boxed/tagged single-word handle ABI** — the generic one-word collapse,
   used by runtime impls that call `rt_core_string_to_cpath` /
   `tagged_text_to_str` on the argument (e.g.
   `src/runtime/runtime_native.c:14113`, `src/compiler_rust/runtime/src/value/sffi/file_io/file_ops.rs:1405`).

`rt_file_write_text_at` belongs to convention 2, but it is **absent from
`text_arg_indices`**, so the cranelift-direct lowering applies its default
`text` extern bridge: each `text` arg is converted with `rt_interp_cstr`
(autodetecting tagged-or-raw) and the resulting **raw NUL-terminated pointer**
is passed as the single word. The strict-handle runtime then rejects the raw
cstr (`rt_core_as_string`/`tagged_text_to_str` fails on a non-tagged pointer)
and returns -1 before any libc call.

Disassembly evidence (planner binary from the 2026-10-10 qualification run,
admission dir under the isolated worktree `.simple/storage/build/bootstrap/admission/`):

    planner_file_write:
      bl rt_string_data; bl rt_string_len; bl rt_file_remove   # (ptr,len) split — OK
      bl rt_interp_cstr; bl rt_interp_cstr
      bl rt_file_write_text_at                                 # receives raw cstr — rejected

This is a compiler codegen defect (wrong bridge selection for strict-handle
externs), not a reachable-guard bug in the runtime: the identical call succeeds
when the runtime receives a real tagged handle (interpreter/seed path).

## Latent call sites (same defect, not fixed here)

Any natively-compiled (cranelift-direct) caller of a strict-handle
`rt_file_write_text_at` is silently broken the same way; interpreter callers
are fine. Known declarations:

- `src/lib/nogc_sync_mut/io/file_ops.spl:24` (`write_file_text`, line ~200) —
  used across std io in native builds.
- `src/lib/nogc_async_mut/io/mod_stub.spl:11`.
- `src/compiler/70.backend/backend/llvm_backend_tools.spl:27` (IR dumps; the
  return value is discarded at lines ~180/~375, so the failure is silent).
- `src/compiler/10.frontend/core/interpreter/eval_builtins.spl:19` —
  interpreter dispatch only; correct by construction.

## Fix applied (call-site workaround)

`src/app/cli/bootstrap_reason_planner.spl` now uses `rt_file_write_text`
(registry row `Some([0, 1])`, C ABI `(path_ptr, path_len, content_ptr,
content_len)`, `runtime_native.c:14230`, pure-Simple twin
`src/runtime/simple_core/core_fs.spl:520`) instead of
`rt_file_write_text_at`. `"wb"` create+truncate is exactly the planner's
remove-then-write-fresh-receipt semantics.

## Proper compiler fix (follow-up lane)

Teach the pure-Simple extern-call lowering to pass the tagged handle (no
`rt_interp_cstr`) for strict-handle runtime entry points. Options: extend the
registry with an explicit boxed-handle row set (negative of the (ptr,len)
table), or make the cranelift bridge consult a handle-ABI table mirroring the
runtime's `runtime_sffi.rs` specs. Must be reviewed against
doc/05_design/compiler/codegen/pure_simple_text_extern_abi_fix_plan.md §4.2/4.3
(lockstep with the Rust twin) — deliberately NOT done in the release fix lane.

## Evidence

- /tmp/beta-qual-evidence/planner.strace (zero write syscalls)
- /tmp/beta-qual-evidence/stage2.log (`planner-execution-nonzero-exit`)
- /tmp/beta-qual-4159b0b6/QUALIFICATION_EVIDENCE.md


## Verification & Close (2026-12-07, session `goal-a2-a1-4`)
- Fix already landed on `origin/release/1.0.0` (`6762abd345f`: `boxed_text_arg_indices` includes `rt_file_write_text_at` -> `[0, 2]`, `rt_file_write_text_at_cached` -> `[1]`, `rt_file_write_text_at_cached_repeat` -> `[1]` in `src/compiler/50.mir/text_extern_abi.spl:347-349`).
- Verified:
  - Stage-3 `/home/yoon/dev/simple/bin/simple native-build --backend llvm` of `rt_file_write_text_at` probe: `BUILD_LLVM_RC=0`, native execution printed `WRITE_TEXT_AT_CRANELIFT_OK` (`RUN_LLVM_RC=0`). (Note: Stage-3 `--backend cranelift` AOT config wrapper `spl_cranelift_new_aot_module_config_v2` is separately stubbed in `core-c-bootstrap`; `cranelift_codegen_adapter.spl` `cl_translate_call` passes `MirCallOrigin.Foreign` `i64` boxed handles directly via `cl_import_call_signature`.)
  - `test/01_unit/compiler/mir/atomic_write_text_extern_spec.spl`: `4 total, 4 passed, 0 failed`.
  - `test/01_unit/compiler/mir/write_text_at_boxed_extern_abi_spec.spl`: `4 total, 4 passed, 0 failed` (MIR lowers `rt_file_write_text_at`, `_cached`, `_cached_repeat` with `rt_string_new` and zero `rt_interp_cstr`).
  - `test/01_unit/compiler/backend/cranelift_runtime_import_seed_parity_spec.spl`: `5 total, 5 passed, 0 failed`.
  - `test/01_unit/compiler/backend/cranelift_aot_object_emission_spec.spl`: `5 total, 5 passed, 0 failed`.
- Close evidence: `reproducer=test/01_unit/compiler/mir/atomic_write_text_extern_spec.spl`, `prevention=test/01_unit/compiler/mir/write_text_at_boxed_extern_abi_spec.spl`.
