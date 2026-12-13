# Native: `"{a() and b()}"` interpolation fails llc (ptr vs i64 type mismatch)
## Fix landed 2026-11-25 — source fix verified; native execution pending

(Supersedes the 2026-09-16 normalization-pass "needs owner triage" note.)

**Status:** CLOSED (verified 2026-12-13 on rc-1.0.0-rc.74) — prior note: fix-implemented-verification-pending (source fix verified; native-build + llc-18 executable linking/execution pending)  **Found:** 2026-07-16 (p_shortcircuit lane)  **Path:** native-build --entry (strict-llvm)
```simple
fn t() -> bool:
    return true
fn main() -> i64:
    print("v={t() and t()}")   # build fails: llc exit 1
    return 0
```

`llc-18: '%lNN' defined with type 'ptr' but expected 'i64' — %t5 = inttoptr i64 %lNN to ptr`

## Notes

- PRE-EXISTING at base de7cb5a238a: reproduces identically with and without the
  p_shortcircuit Bool-result fix for the And/Or lowering (only the local number
  shifts, `%l18` pre / `%l20` post), so it is not caused by that change.
- A logical `and`/`or` result used in a string interpolation slot routes
  through `coerce_concat_operand` (expr_dispatch.spl); some operand along that
  chain ends up `ptr`-typed where the emitter expects `i64`, producing an
  invalid `inttoptr` whose source is already a pointer.
- LOUD failure (build error), not silent-wrong output. Plain `print(a and b)`,
  `if`/`while` conditions, `val` bindings, and nested `and`/`or` all build and
  run correctly with the short-circuit lowering + Bool-result fix.

## Root cause and fix

`ssa_alloca_transform_blocks` renames slotted definitions to fresh locals that
have no `MirLocal` entry. `translate_const` therefore used its native-integer
fallback for the renamed `Const(Str, Opaque("str"))`, leaving the emitted GEP
recorded as `i64` when the generated Store needed `ptr`. Fresh constant locals
now take their type from the Const instruction itself; declared locals retain
their pre-registered type. A focused LLVM regression and strict dual-backend
interpolation case cover the failure. Execution remains pending because this
lane was limited to static/source verification.

## Repro

`env -u SIMPLE_BOOTSTRAP -u SIMPLE_RUNTIME_PATH SIMPLE_NO_STUB_FALLBACK=1 bin/simple native-build --entry <case>.spl -o <bin> --clean`


## Verification 2026-11-25 (p2w4-al lane, Windows host)

Code inspection at release/1.0.0 HEAD: the fix described under "Root cause and
fix" is present in `src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl`
(`translate_const`, ~line 2615): fresh SSA-renamed constant locals with no
`MirLocal` entry now take their LLVM type from the Const instruction itself
(`local_types.has(dest_id)` branch at lines 2620-2628), with the comment
explicitly citing the poisoned-pointer-constant mechanism this bug records.
Execution evidence is NOT claimed: `native-build --entry` with llc-18 is not
available on this Windows host, and the pinned seed binary cannot load the
current tree (`unknown decorator '@representation_boundary'` in
`src/app/test_runner_new/test_runner_client.spl`), so no spec run was possible.
Closure rests on source inspection only, as stated.

## Verification 2026-11-26 (bf-2 lane, Windows host)

- `test/01_unit/compiler/backend/llvm_copy_move_alloc_spec.spl --mode=interpreter`
  (via `wa3_shared_bin/simple.exe`, `SIMPLE_LIB=C:\dev\wt\bf-2-compiler-mir-backend\src`):
  7/7 passed.
- Added `test/01_unit/compiler/backend/llvm_interp_logical_and_or_spec.spl` (4/4
  passed, 0 lint warnings): examples 1, 2, and 4 lower `print("v={t() and t()}")`,
  `print("w={t() or f()}")`, `SdnValue.Dict(...)`, and `code.to_string(16).upper()`
  end-to-end through `parse_full_frontend -> HirLowering -> MirLowering -> MirToLlvm`;
  example 3 builds a synthetic `MirModule` directly (`Alloc` + orphan
  `Const(Str, Opaque("str"))` + `Store`) and lowers it through
  `MirToLlvm.translate_module`.
- Compiled the emitted LLVM IR for `print("v={t() and t()}")` and
  `print("w={t() or f()}")` with host `clang version 23.1.2` (`clang.exe -x ir -c`):
  both exited 0 with no `ptr` vs `i64` or invalid `inttoptr` errors.
- Full native-build executable linking/execution remains pending a Linux/llc-18
  lane (disallowed in this BF-2 interpreter lane).

## Addendum 2026-12-08 (lane goal-a2-v6)

- Confirmed `translate_const` `local_types.has(dest_id)` fix in `src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl:2761-2771`.
- Re-verified on ARM64 Linux (`--mode=interpreter`):
  - `test/01_unit/compiler/backend/llvm_interp_logical_and_or_spec.spl`: `4/4` PASS
  - `test/01_unit/compiler/backend/llvm_copy_move_alloc_spec.spl`: `7/7` PASS
- Synced doc status to `fix-implemented-verification-pending` (`wait-verify`): Linux `native-build` + `llc-18` executable linking/execution remains pending.
