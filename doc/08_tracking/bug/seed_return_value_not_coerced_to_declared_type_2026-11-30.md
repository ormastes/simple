# Seed returns a value without coercing it to the declared return type (2026-11-30)

Status: open (found while fixing
seed_call_arg_double_eval_after_overload_probe_2026-11-28; not fixed there).

## Symptom

```simple
me fn read_u8() -> i64:
    val value: u8 = 7
    value
```

The Rust seed interpreter returns a `u8`-tagged runtime value
(`Value::UInt { width: 8 }`) from a function declared `-> i64`. Callers then
see `u8`: `value_matches_type(u8, i64)` is false, so the overload probe in
`evaluate_identifier_user_call` scores no candidate for `f(reader.read_u8())`
where `f(tag: i64)`. That non-match is what exposed the argument double
evaluation. Native lowering widens to `i64` at the return.

## Expected

The returned value is coerced to the declared scalar return type (here
`Value::Int`), matching MIR, so a later typed parameter accepts it.

Repro: src/compiler/00.common/cache_contract/physical_tld_v1.spl
`ThreePayloadContractReaderV1.read_u8`; `SIMPLE_DEBUG_OVERLOAD_SELECT=1` shows
`[type-match] expected=i64 runtime=u8 ... matched=false`.
