# Contract.save returns Ok without writing the file

- **ID:** contract_save_returns_ok_without_writing_2026-12-22
- **Status:** CLOSED (fixed 2026-12-22)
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

## Resolution (2026-12-22, Lane N1)

Selected Option 1 (delete `Contract.save` from pure `src/lib/common/contract.spl` and repair specs):

1. Confirmed 0 callers of `Contract.save` in `src/`, `examples/`, `tools/`, and `scripts/`.
2. Deleted `fn save(path: text) -> Result<(), text>:` from `src/lib/common/contract.spl`, keeping `to_pact_json()` and all other pure types and builders intact.
3. Bumped `simple_common` in `config/build/carbon_lib_packs.sdn` from `2.27.0` (`abi 2.27`) to `3.0.0` (`abi 3.0`) for the method removal and resealed its `.csm` sidecar.
4. Replaced `context "Contract persistence":` (`it "saves contract to JSON file":`) in `test/01_unit/lib/common/contracts/contract_testing_spec.spl` with `context "Contract serialization":` verifying `Contract.to_pact_json()` consumer, provider, and interaction details (`22/22` PASS).
5. Added `test/01_unit/lib/common/contracts/contract_pure_boundary_regression_spec.spl` verifying the pure `src/lib/common/contract.spl` boundary (no `save` method), empty/multi-interaction `to_pact_json()`, and `MockServer.verify()` guards (`4/4` PASS).
6. Updated both `test/feature/usage/contract_persistence_feature_spec.spl` (`6/6` PASS) and `test/03_system/feature/usage/contract_persistence_feature_spec.spl` (`6/6` PASS) to serialize via pure `Contract.to_pact_json()`, persist explicitly via `std.nogc_sync_mut.io_runtime.file_write_exact`, and assert real failure (`wrote == false`, `file_exists == false`) on nonexistent parent directories instead of the vacuous `result.is_err() or result.is_ok()`.
