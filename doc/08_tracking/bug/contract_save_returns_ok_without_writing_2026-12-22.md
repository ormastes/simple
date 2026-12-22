# Contract.save returns Ok without writing the file

- **ID:** contract_save_returns_ok_without_writing_2026-12-22
- **Status:** open
- **Severity:** P3
- **Source:** `src/lib/common/contract.spl:46`

`Contract.save(path)` builds the contract text in `parts`, never uses `path` or
`parts`, and returns `Ok(())`. A caller is told the contract was saved when no
file exists, including for a path that cannot be written.

## Reproduction (Rust seed `ff153e6b44e2671e`, JIT and interpreter)

Create `Contract(consumer: "a", provider: "b", interactions: [])`, then call
`save` with a writable path and with `/nonexistent/dir/x`. Both return `Ok`;
`file_exists` is false for the writable path.

## Callers

No caller in `src`, `examples`, `tools` or `scripts`. Two `@tag:in-development`
specs, `test/feature/usage/contract_persistence_feature_spec.spl` and its
`test/03_system/feature/usage/` twin, call `contract.save` through a `ct` name
that they never import, so they do not reach this method. Their failure case
asserts `result.is_err() or result.is_ok()`, which cannot fail.
`test/01_unit/lib/common/contracts/contract_testing_spec.spl` imports the module
but skips `save`, blaming an interpreter limitation.

## Decision needed

`src/lib/common` holds pure functions, so the write cannot be added in place:

1. delete `save` (no callers), or
2. keep a pure text renderer here and move the write to a sync facade under
   `src/lib/nogc_sync_mut`, returning the real write error.

Either way, the "saves contract to JSON file" example must stop claiming a save
that it does not perform.
