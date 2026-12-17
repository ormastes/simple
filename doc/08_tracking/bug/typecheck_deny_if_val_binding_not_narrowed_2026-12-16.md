# Typecheck pass reports type mismatches on guarded optionals

- **Severity:** P2 (a `critical`/`verified` build rejects correct code)
- **Found:** 2026-12-16, lane closeout1-l2-semantic-interp, while verifying
  `option_binding_passed_to_nonoptional_param_accepted_2026-12-13`
- **Component:** HM inference (`src/compiler/30.types/type_infer/`), surfaced by
  `collect_module_typecheck_receipt_v1` (`src/compiler/80.driver/hir_typecheck_consumer_v1.spl`)
- **Status:** closed (fixed in `d3c4bd1f311`, 2026-12-17)

## Reproduction

Lower each source and call
`collect_module_typecheck_receipt_v1("c", hir, TypecheckPassSeverity.Deny)`,
as `test/01_unit/compiler/type_infer/optional_enum_payload_argument_spec.spl` does.
Shared prelude: `struct Item:\n    n: i64\n\nfn detail(it: Item) -> i64:\n    it.n`.

A. `if val` on an optional parameter:

```simple
fn walk(start: Item?) -> i64:
    if val s = start:
        detail(s)
    else:
        0 - 1
```

`errors=1`: `type mismatch: expected Named(..), found Optional(Named(..))`.

B. `if val` on an optional enum payload (`enum Kind: Range(start: Item?, end: Item?) / Leaf(v: i64)`):

```simple
fn walk(k: Kind) -> i64:
    match k:
        case Kind.Range(start, end):
            if val s = start:
                return detail(s)
            return 0 - 1
        case Kind.Leaf(v):
            return v
```

`errors=1`, same message as A.

C. One-line early return (may be a separate defect: the message is about the
`if` statement's type, not about narrowing):

```simple
        case Kind.Range(start, end):
            if not start.?: return 0 - 1
            return detail(start)
```

`errors=1`: `type mismatch: expected Int(64, true), found Unit`.

Measured by seed-run of the compiler library at release `522f1057152`
(seed sha256 `57c1842b8d223f59`, `cargo build --profile bootstrap` of that tree).

## Effect

The inference diagnostic is produced at every severity. Under Advisory the
consumer does not promote it (receipt `errors=0`), under Warn it is a warning,
under Deny it fails the build. It is one reason the full inference pass cannot
become a default compile gate.

No fix attempted. No regression spec yet.

## 2026-12-17 · Resolution (TODO 1525)

Fixed on `work/p15-typecheck-20261217` (`d3c4bd1f311`):
- `src/compiler/30.types/type_infer/inference_control.spl` (`infer_stmt` `Let` arm): recognizes synthetic `if val` / `while val` / `?.` `ExistsCheck` bindings (`implicit_option_binding` or unannotated-provenance non-optional lowered `type_`), checks payload against lowered `type_` via `subsume`, records `if_val_locals[symbol.id] = true`, and binds the synthetic local as `Optional(payload)` so the desugared `s != nil` check neither triggers `E-TYPE-NIL-COMPARE` nor mismatches `T` vs `T?`.
- `src/compiler/35.semantics/narrowing.spl` (`analyze_condition_with_nil_policy`) and `src/compiler/30.types/type_infer/inference_expr_ops.spl` (`_analyze_if_condition`): allows `NamedVar != nil` / `== nil` narrowing specifically for `if_val_locals` / `exists_check_locals`, keeping ordinary `NamedVar != nil` unnarrowed.
- `src/compiler/30.types/type_infer/inference_expr.spl` (`MatchCase` + `_match_arms_cover_type`) and `inference_control.spl` (`declared_enum_variant_lists`): pushes/pops per-arm narrowing scopes in `MatchCase` and recognizes exhaustive user-enum matches whose arms all terminate (`return ...`), eliminating the spurious `expected Int(64, true), found Unit` error on Case C.

Verified under `TypecheckPassSeverity.Deny` via:
- Reproducer: `test/01_unit/compiler/type_infer/typecheck_deny_if_val_narrowing_spec.spl` (6/6 PASS)
- Prevention: `test/01_unit/compiler/type_infer/typecheck_deny_if_val_narrowing_prevention_spec.spl` (3/3 PASS)
