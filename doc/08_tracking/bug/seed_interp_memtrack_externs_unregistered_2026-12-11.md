# Seed interpreter registers no `spl_memtrack_*` extern

- **Date:** 2026-12-11
- **Status:** OPEN
- **Severity:** P2 (blocks interpreter-mode specs that enable the memory tracker)
- **Area:** Rust seed interpreter extern registry

## Symptom

Any spec that reaches the memory tracker under `simple test` (seed,
interpreter mode) fails the example with a semantic error instead of running:

```text
semantic: src/lib/nogc_async_mut/mem_tracker/lease_v1.spl:65:5: unknown extern function: spl_memtrack_is_enabled
```

Removing that call moves the failure to the next one
(`unknown extern function: spl_memtrack_disable`), so the gap covers the whole
family, not one symbol. The C runtime defines all of them
(`src/runtime/runtime_memtrack.c`) and native builds link and run them.

## Affected scenarios

- `test/01_unit/lib/sanitizer/sanitizer_facade_lease_spec.spl` — "keeps LSan
  included in san_enable_all and isolates overlapping consumer leases"
- `test/02_integration/app/spy/spy_broker_and_evidence_recovery_spec.spl` —
  "returns lease counters to zero steady state after 1,000 sequential sessions"

Both flows pass natively in `test/fixtures/spy/native_qual_probe/main.spl`
(`san_enable_all_includes_lsan`, `manual_lease_survives_san_disable`,
`soak_1000_leases_zero`).

## Reproduce

```sh
src/compiler_rust/target/bootstrap/simple test test/01_unit/lib/sanitizer/sanitizer_facade_lease_spec.spl --no-session-daemon
```

## Fix direction

Register `spl_memtrack_enable`, `spl_memtrack_disable`, `spl_memtrack_is_enabled`,
`spl_memtrack_snapshot`, `spl_memtrack_count_since`, `spl_memtrack_bytes_since`,
`spl_memtrack_live_count`, `spl_memtrack_live_bytes` and `spl_memtrack_reset` in
the interpreter's extern dispatch, backed by the runtime's own functions.
