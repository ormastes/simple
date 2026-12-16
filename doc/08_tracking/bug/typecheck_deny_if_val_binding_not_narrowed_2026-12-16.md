# Typecheck pass reports type mismatches on guarded optionals

- **Severity:** P2 (a `critical`/`verified` build rejects correct code)
- **Found:** 2026-12-16, lane closeout1-l2-semantic-interp, while verifying
  `option_binding_passed_to_nonoptional_param_accepted_2026-12-13`
- **Component:** HM inference (`src/compiler/30.types/type_infer/`), surfaced by
  `collect_module_typecheck_receipt_v1` (`src/compiler/80.driver/hir_typecheck_consumer_v1.spl`)
- **Status:** open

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
