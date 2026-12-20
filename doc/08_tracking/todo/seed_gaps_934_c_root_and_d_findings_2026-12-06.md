# Seed gap findings — todo row 934 items (c) root cause and (d)

Date: 2026-12-06 (updated 2026-12-07 with verification results)
Lane: work/seed-gaps-934-20261206 (row 934, P2 "Rust seed gaps")
Host: Windows 11 (EVO-X5Pro), release/1.0.0 tip 99f08f508b4, seed rebuilt
from this branch (`cargo build --profile bootstrap --target
x86_64-pc-windows-gnullvm -p simple-driver`, llvm-mingw clang).

Row 934 named four seed gaps. Items (a) and (b) are fixed in the same PR as
this note; this document carries the sharpened findings for the root fix
behind (c) — whose named specs are unblocked here by the documented rename
remediation — and for the whole of (d), which exceeds a single lane's cycle
budget.

## (c) same-name merging — named specs fixed by rename; interpreter root fix open

What the row observed, reproduced on the rebuilt seed (before the renames):

- `test/01_unit/doctest/matcher_spec.spl` 20/23: `normalize("hello  ")`
  returned its input untrimmed. Mechanism: the spec's bare `normalize(...)`
  call dispatched to `pub fn normalize(path: text) -> text` in
  `src/lib/nogc_sync_mut/path.spl:127` (pulled in by std.spec's closure)
  instead of the doctest matcher's own same-signature `fn normalize(s: text)`
  in `src/lib/common/doctest/matcher.spl`. Same signature, so arg-type
  overload scoring cannot discriminate; the flat name registry keeps one
  winner.
- `test/01_unit/compiler/verification/tool_checker_spec.spl` 2/3:
  `checker.CheckResult(file_results: [ok, bad])` died with "class
  `CheckResult` has no field named `file_results`". Mechanism: the
  interpreter keys classes by bare name across all co-compiled modules, and
  `class CheckResult` in
  `src/compiler_rust/lib/std/src/verification/lean/verification_checker.spl:34`
  (reached through checker.spl's own `use verification.regenerate`) won over
  the struct of the same name in
  `src/compiler/90.tools/verify/checker.spl:61`.

The rename remediation (the exact fix the collision warning itself
prescribes, per
`doc/08_tracking/bug/jit_co_compiled_definition_ambiguity_debt_2026-09-15.md`):

- `matcher.spl` `normalize` -> `normalize_ws` (+4 spec call sites).
- `checker.spl` `CheckResult` -> `ProofCheckResult` (+ both importing specs,
  `test/01_unit/compiler/verification/tool_checker_spec.spl` and
  `test/00_formal_verification/compiler/tool_checker_spec.spl`).

Verified on the rebuilt seed after the renames: matcher_spec 23/23,
tool_checker_spec 3/3, the 00_formal twin 11/11, and the other
`match_output` importer `test/01_unit/doctest/runner_spec.spl` 29/29.

The row also names "the `_contains` function with 9 defs"
(`src/app/build/clang_policy/evaluator.spl:66`,
`src/app/build/targets/build_explain.spl:114`,
`src/compiler/99.loader/completeness_seal/seal.spl:166`,
`src/compiler/99.loader/completeness_seal/required_interfaces.spl:77`,
`src/compiler/35.semantics/lint/nogc_own/checker.spl:82`,
`src/compiler/10.frontend/cache_artifact/macro_reference_projector.spl:121`,
`src/lib/common/ui/widget_hit.spl:22`,
`src/lib/common/algorithm_utils.spl:352`,
`src/compiler/00.common/assurance/package_pins.spl:548`). Those copies are
behavior-identical private helpers; no failing assertion in the named specs
implicates them, so they are left to the tracked rename-lane debt rather
than renamed speculatively in this PR.

Root cause (still open, compiler-owner lane): the seed's tree-walk
interpreter resolves a bare cross-module call through the flat
`functions: HashMap<String, Arc<FunctionDef>>` registry (a selective `use`
in one module overwrites the same key another module imported,
`src/compiler_rust/compiler/src/interpreter/node_exec.rs:1284`), and classes
through the analogous bare-name class registry, so a same-named definition
from another co-compiled module silently wins; there is no "the caller
neither defines nor imports it" check. The HIR/JIT lane fails closed instead
(owner decision 2026-11-09, `flatten_ambiguous_callable`,
`src/compiler_rust/compiler/src/hir/lower/lowerer.rs:1686`). Recorded as
residual 1 of the ambiguity-debt doc (2026-11-11 triage): "the seed
interpreter lane remains the warned-flat-pick fallback." Row 934 item (c)
IS that follow-up for the interpreter half.

Why the root fix is not in this PR: failing closed in the interpreter needs
per-caller owner/import knowledge at the call site — the interpreter twin of
the HIR `flatten_owned_callable` tables (owner glob sources, re-export
chasing, per-caller selective imports). That is a compiler-owner-sized
change to the most central interpreter path, not a 3-cycle fix.

Acceptance for the root fix: the seed interpreter raises the same
`ambiguous call to '<name>': N co-compiled definitions ...
[compiler_cross_module_private_symbol_collision]` error the HIR lane raises
for both the function and the class shape above, and
`test/01_unit/compiler/interpreter/ambiguous_co_compiled_fn_call_error_spec.spl`
passes on a pure-interpreter run (`func_table_reset` is `pub` again, so the
2026-11-11 load blocker is gone).

## (d) Windows cache-host root stubs — implementation-shaped findings

Gap: on Windows the Rust runtime (the provider the seed binary links) stubs
the ENTIRE cache-host authority v1 ABI to fail-closed -1:

- `src/compiler_rust/runtime/src/cache_host_authority_v1.rs:1582`
  `mod windows_unsupported` — 22 `unsupported!(...)` stubs
  (`rt_cache_host_open_root_v1` through `rt_cache_host_close_v1`),
  re-exported at `:1627` under `#[cfg(windows)]`.
- The unix lane in the same file is fully implemented (`mod unix`, line 8
  through ~1577), so this is a Windows-only provider hole, not an ABI gap.

Repro (any Windows host, seed or `cargo test -p simple-runtime`):

```rust
// returns -1 (UNSUPPORTED) on Windows; > 0 handle on unix
let h = unsafe { rt_cache_host_open_root_v1(path.as_ptr(), path.len() as i64) };
```

The Simple-level effect: every `std.common.cache_host_authority_v1` facade
call (`src/lib/common/cache_host_authority_v1.spl`) that reaches the seed's
Rust runtime fails closed on Windows, so cache-host-authority features
(reader pins, CAS shards, sealed publish) are unix-only under the seed.

The contract the stub module itself pins (`cache_host_authority_v1.rs:1583-1588`):
"traversal with CreateFileW and FILE_FLAG_OPEN_REPARSE_POINT, containment
proved with GetFinalPathNameByHandleW, FileIdInfo/size/write-time receipts on
the same handle, publish with FILE_RENAME_INFO_EX +
FILE_RENAME_FLAG_FAIL_IF_EXISTS. Pathname-only emulation is forbidden."

The reference implementation already exists IN THIS TREE, in C:
`src/runtime/runtime_cache_host_authority_v1.c:55-428` (`#ifdef _WIN32`
section, ~370 lines): per-capability handle ancestry retained without DELETE
sharing, SRWLOCK per capability, reparse points fail closed, UNC/device roots
fail closed. It has a Windows selfcheck:
`src/runtime/test/rt_cache_host_windows_v1_selfcheck.c` (plus
`rt_cache_host_windows_sealed_v2_selfcheck.c` for the v2 lane).

Fix shape (estimated 1-2 focused days, NOT attempted here — exceeds this
lane's 3-cycle budget because each runtime-crate build+selfcheck cycle on
the Windows host is ~30+ min and the port is ~370 lines of unsafe Win32):

1. Port the C `_WIN32` section to a `mod windows` in
   `cache_host_authority_v1.rs` using `windows-sys` (already in the vendored
   dependency set — confirm before starting), keeping the C semantics
   1:1 (token registry, per-cap locks, handle-ancestry array, CW_* limits).
2. Port `rt_cache_host_windows_v1_selfcheck.c`'s scenarios to a
   `#[cfg(windows)]` Rust test module in the same file (the unix lane's
   in-file tests are the pattern).
3. Add the Simple-level spec the row asks for ("add a spec for ... (d) if
   none exists when fixing"): open a temp root, write+seal+read back one CAS
   object through `std.common.cache_host_authority_v1`, assert receipts —
   gated to run on Windows once the provider exists.
4. Gate: `cargo test -p simple-runtime cache_host` on Windows, plus the
   existing unix tests unchanged (no cfg(unix) behavior change).

Do NOT "fix" this by relaxing the stub to pathname-based emulation — the
module doc forbids it, and the C implementation shows the admitted shape.

Note: the v3 namespace ABI (`rt_cache_host_namespace_*_v3`) is
fail-closed -3 on EVERY target in BOTH providers by deliberate decision
(`cache_host_authority_v1.rs:1630-1645`,
`src/runtime/runtime_cache_host_authority_v1.c:35-53`) — that is intended
behavior, not part of this gap.
