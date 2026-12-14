# TODO: MIR type model has no `Option(T)` (type-model gap)

Source: post-merge Fable review of #8602, 2026-11-12.

`src/compiler/50.mir/mir_types.spl` (the `MirTypeKind` aggregates, about lines 190-196) has an exact logical
`Result(ok: MirType, err: MirType)` but no `Option(T)`. An `f64?` / `T?` value
is therefore typed by its runtime carrier: the enum-constructor retag in
`src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl` (about line 6227) gives it
`Opaque("enum")`. The payload type `T` is erased from the MIR type.

Consequences seen so far:
- `test/01_unit/compiler/50.mir/enum_match_divergence_spec.spl` has to pin
  `Opaque("enum")` for `f64?` returns (#8602). It cannot check that the
  payload is `f64`.
- Any MIR consumer that needs the Option payload type has to recover it from
  HIR, as Result consumers no longer do.

Wanted: an exact `Option(inner: MirType)` kind, mirroring `Result`. Native
backends would lower it to the tagged runtime handle only through an explicit
ABI mapping, so the semantic type is never erased to `Opaque("enum")`.
Not started; no owner yet.

## Lifecycle decision (2026-12-12, Subsystem plan 1 triage, `kimi-win-rel100-sub1-lane11`)

- **Decision:** defer adding `MirTypeKind.Option(inner: MirType)` until a
  dedicated MIR type-model revision. Adding a `MirTypeKind` variant changes the
  serialized HIR/MIR interface codec, `mir_verify`, borrow/loan payload
  classification, and every backend's exhaustive type match; doing it as a
  drive-by from a marker-only TODO would fork the ABI without a migration plan.
- **Current contract (pinned):** `Opaque("enum")` is the intentional MIR carrier
  for `T?` / `Option(T)` values until that revision. Consumers that need the
  payload type (`f64`, struct, etc.) read it from HIR, as documented above.
- **Executable evidence:** `test/01_unit/compiler/50.mir/enum_match_divergence_spec.spl`
  now runs green on the rebuilt Rust seed (`Simple v1.0.0-rc.1`,
  `release/1.0.0 @ 24c435b3092`, Windows x86-64, `--mode=interpreter --clean`):
  **8/8 examples passed** (`MIRV-005e` clean, exact `Opaque("enum")` return and
  live match-merge checks). Its stale `# UNEXECUTED` header marker is removed.
- **Re-open condition:** file a dedicated architecture/MDSOC task when a MIR
  consumer needs payload-typed `Option(T)` in MIR itself (rather than via HIR).
