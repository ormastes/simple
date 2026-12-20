# Native: method returning text prints raw handle integer

**Status:** FIX IMPLEMENTED, VERIFICATION PENDING — projected from `bug_db.sdn` status `fix-implemented-verification-pending` on 2026-12-11; this record had no Status line.
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Status (2026-07-16):** RESOLVED for strict-llvm (see Resolution below);
strict-cranelift is blocked by a separate PRE-EXISTING backend failure
("Failed to declare module statics", reproduced at baseline eaee86e1e4d with
no source changes).
Originally reproduced at main tip c8f4b62261a (after the rt_dict/rt_tuple
extern-migration revert). Found while verifying
`native_method_cleanup_global_misresolution_2026-07-13` (lane method_cleanup).

A struct impl method returning `text` builds and dispatches correctly under
`native-build --entry`, but `print()` of the returned value emits a raw
runtime-handle integer instead of the string content.

Repro (dual-backend protocol):

```simple
struct Widget:
    name: text

impl Widget:
    fn describe(self) -> text:
        return "widget:" + self.name

fn main() -> i64:
    val w = Widget(name: "w1")
    print(w.describe())
    return 0
```

- Oracle (`env -u SIMPLE_BOOTSTRAP bin/simple run`): `widget:w1`
- Native (`env -u SIMPLE_BOOTSTRAP bin/simple native-build --entry ... --clean`
  then run): a raw integer such as `99089996469537` (varies per run), rc 0.

Not a regression from the 2026-07-15/16 churn: reproduces identically at
ca1e18c1744^ (pre "wip(os): checkpoint memory leveling native verification")
and at c8f4b62261a. Same-shaped programs whose methods return `i64` have full
parity (see `method_owner_dispatch` in
`scripts/check/check-native-seed-parity.shs`), so this is a text-return
decode/print gap on the method-call result path, not a dispatch defect. Likely
area: method-call result typing in
`src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl` (result local
not registered as text/runtime-string, so `print` lowers to the integer
variant).

## Source fix

HIR callable predeclaration now records complete signatures for local and
imported instance/static methods, including implicit receivers and inherited
trait defaults. MIR method-call lowering therefore receives the declared text
return shape instead of its former untyped `i64` fallback. Focused HIR/MIR
tests cover local, aliased-import, static, and inherited-default paths; the
native parity harness now includes `method_text_return` for both LLVM and
Cranelift.

## Resolution (2026-07-16, lane q_text_return)

The predeclaration fix above closed the instance-method RESULT typing (print
of `w.ret_name()` decoded correctly at tip), but the parity case still failed
because of two residual i64-mistyped locals, both root-fixed at HIR lowering:

1. **`self.<field>` inside a method body had no HIR type.** The Field-expr
   typing shim in `src/compiler/20.hir/hir_lowering/expressions.spl` only
   resolved field types for bases registered in `local_struct_types`
   (`val x = StructName(...)` bindings). A `self`/`me` base — or any typed
   param — missed it, so MIR defaulted the field local to i64 and
   `coerce_concat_operand` rendered the text field's tagged handle as a
   decimal: `"widget:" + self.name` printed `widget:98305384974848`.
   Fix: the shim now also recovers the owning struct from the base symbol's
   own declared type, falling back to `current_method_self_type` for a
   `self`/`me` base without an explicit annotation.

2. **Static impl methods lowered under a fresh UNTYPED symbol.** The parser
   marks statics `is_method=false`, so `lower_function`
   (`src/compiler/20.hir/hir_lowering/_Items/declaration_lowering.spl`) never
   owner-qualified the name, missed the predeclared typed symbol
   (`Widget::category`), and defined a fresh plain `category` symbol with
   `type_ = nil`. That symbol is what MIR's `static::{Owner}::{method}`
   dispatch carries, so `resolved_call_return_type` fell back to i64 and
   `print(Widget.category())` rendered the raw handle. Renaming the symbol is
   NOT viable (the definition is also emitted from the module-functions copy
   under the plain name; a qualified call site fails to link — verified:
   ld.lld undefined `Widget.category`). Fix: the fallback definition now
   attaches the static's full `declared_callable_type` signature.

Evidence (worktree at eaee86e1e4d + fix):
- Before: native strict-llvm printed `widget:98305384974848` / `98305384974861`.
- After: parity case source prints `widget:w1` `/` `static` (rc 0), matching
  the oracle; controls pass natively with oracle parity: text-returning free
  function, method result in concat (`d + "!"`), comparison
  (`d == "widget:w1"` -> cmp_ok), direct field print, static result in concat.
- `scripts/check/native-smoke-matrix.shs`: 15/15, fail=0, fallback_hits=0.

`method_text_return_cranelift` remains blocked by the pre-existing cranelift
"Failed to declare module statics" backend failure (fires at unmodified
baseline for the same source; separate root, not a text-return typing issue).


## Triage 2026-11-04 (mir slice 16)
Resolution section records strict-llvm parity fixed (HIR signature predeclaration + self.field typing).
Strict-cranelift is blocked by a separate backend failure. Status fix-implemented-verification-pending.
Verify: `scripts/check/check-native-seed-parity.shs` case `method_text_return` on stage3, both backends.

## Triage 2026-11-25 (work/p2w4-af-20261125)

The "Open 2026-09-16 — needs owner triage" header is stale bookkeeping; the
body already records RESOLVED for strict-llvm (2026-07-16) with
verification pending on a stage3 binary (2026-11-04). Both root-fixes are
confirmed present at `origin/release/1.0.0`:
the `self.<field>` typing shim via `current_method_self_type`
(`src/compiler/20.hir/hir_lowering/types.spl:1611-1619`, field set from
`_Items/declaration_lowering.spl`) and the static-method fallback attaching
the full `declared_callable_type` signature
(`src/compiler/20.hir/hir_lowering/_Items/declaration_lowering.spl:245-266`).
The parity case `method_text_return` exists at
`scripts/check/check-native-seed-parity.shs:2268` expecting `widget:w1/static`.

Re-execution on stage3, both backends, remains pending: this session has
only the pinned Rust seed v1.0.0-rc.1, which is bootstrap-only and cannot
drive the pure-Simple native-build parity harness. The strict-cranelift
"Failed to declare module statics" blocker noted above is unchanged and
separately owned. Not independently re-verified here.

## Verification 2026-12-14 (Wave 7 Lane 4, rc-74)

- Confirmed zero active workarounds in `src/` (`src/compiler/20.hir/hir_lowering/_Items/declaration_lowering.spl:146` is an explanatory comment only).
- `simple-bootstrap-1.0.0-rc.74-linux-aarch64` `--entry-closure --backend llvm`:
  - `test/fixtures/repro/verify_sweep2/b03_method_text.spl`: built and ran `PASS method_text` / `hi bob`, `exit=0`.
  - `test/fixtures/repro/verify_sweep/b0_f.spl`: built and ran `PASS` (`Widget(name: "w1").describe() == "widget:w1"`), `exit=0`.
- Specs (`--mode=interpreter`, `SIMPLE_BIN=$RC74_SIMPLE`):
  - `test/01_unit/compiler/50.mir/method_text_return_decode_prevention_spec.spl`: `2/2` PASS.
  - `test/01_unit/compiler/hir/method_text_return_hir_typing_repro_spec.spl`: `1/1` PASS.
- `simple-bootstrap-1.0.0-rc.74-linux-aarch64` `--entry-closure --backend cranelift` on `test/fixtures/repro/verify_sweep2/b03_method_text.spl`: failed in codegen worker (`exit status -134`, SIGABRT, runtime NAMED TRAP `spl_cranelift_new_aot_module_config_v2` trap stub). Because this record explicitly requires dual-backend / non-LLVM native verification, status remains `verification_pending`.


## Closure Verification (`2026-12-17`, `carbon-p2w2`, `linux_aarch64`, Stage-2 `9320c88e`)

- **Status:** `closed` (dual-backend LLVM + Cranelift AOT parity verified).
- **Evidence:**
  - Stage-2 LLVM and Cranelift (`--runtime-bundle core-c-bootstrap`) both compiled and passed `test/fixtures/repro/verify_sweep2/b03_method_text.spl` (`PASS method_text` / `hi bob`, `exit=0`) and `test/fixtures/repro/verify_sweep/b0_f.spl` (`PASS`, `exit=0`), as well as `Widget.describe()`/`Widget.category()` (`widget:w1/static`, `exit=0`).
  - `test/01_unit/compiler/hir/method_text_return_hir_typing_repro_spec.spl`: `1 total, 1 passed, 0 failed`.
  - `test/01_unit/compiler/50.mir/method_text_return_decode_prevention_spec.spl`: `2 total, 2 passed, 0 failed`.
