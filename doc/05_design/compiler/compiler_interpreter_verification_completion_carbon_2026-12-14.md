# Carbon Detail Design v1 — Compiler & Interpreter Verification Completion (`release/1.0.0`)

**Date:** 2026-12-14 (KST)
**Status:** Active Design (`release/1.0.0` @ `87a02954c012`)
**Source Plan:** [plan8_compiler_interpreter_verification_completion_2026-12-14.md](../../03_plan/release/1.0.0/plan8_compiler_interpreter_verification_completion_2026-12-14.md)
**Carbon Replan:** [plan8_compiler_interpreter_verification_carbon_review_replan_2026-12-14.md](../../03_plan/release/1.0.0/plan8_compiler_interpreter_verification_carbon_review_replan_2026-12-14.md)
**Carbon Architecture:** [compiler_interpreter_verification_completion_carbon.md](../../04_architecture/compiler/compiler_interpreter_verification_completion_carbon.md)

---

## 1. Machine-Readable M0 Inventory Schema (`simple.plan8.inventory/v1`)

`doc/03_plan/release/1.0.0/plan8_verification_inventory_2026-12-14.sdn` records four normalized tables parsed via `std.common.sdn` / line-level SDN helpers:
- `producers |id, phase, binary_path, sha256, capabilities, truthfulness_label|`
- `contract_matrix |family, id_range, source_owner, carbon_pack, existing_spec, target_spec, lean_id, tla_id, wave|`
- `lean_mapping |lean_id, package_dir, main_file, theorem_root, target_claim_class, wave|`
- `tla_mapping |tla_id, model_id, spec_file, cfg_file, safety_invariant, mutant_fixture, wave|`
- `priority_defects |tracker_kind, item_id, current_status, owner_shard_or_doc, target_wave, required_evidence|`

---

## 2. Wave 1 Component Designs

### 2.1 `src/app/verify/model_registry.spl` & `verify` CLI Dispatch
- **Lazy Isolation:** Only imported by `src/app/verify/main.spl` when `--model`, `--backend`, `--exec-tlc`, `status`, or `list` is explicitly passed; `--help` and normal compiler entrypoints never import it.
- **Registry Struct:** `RegisteredFormalModelV1(model_id, backend, path, cfg_or_package, expected_roots)`.
- **Fail-Closed Lookup:** Unknown `--model <id>` returns exit code `2` with explicit diagnostic (`unknown formal model: <id>`) rather than returning `0`.
- **Configurable Subprocess Binary:** `verify` uses `env_get("SIMPLE_BINARY")` (fallback `"bin/simple"`), enabling deterministic invocation under P1/P3/P4 without altering PATH.

### 2.2 Portable `src/compiler/90.tools/verify/mutation_check_harness.spl`
- Replaces POSIX `cd /home/ormastes/dev/pub/simple && timeout 180 bin/simple` with `process_run_timeout(simple_bin, ["test", spec_path, "--no-db", "--no-session-daemon"], 180000)` where `simple_bin = env_get("SIMPLE_BINARY")` (default `"bin/simple"`).
- Preserves atomic restore guarantees and adds `run_temp_copy_mutation_check` for isolated temp-fixture mutation verification.

### 2.3 Reusable Differential Runner (`test/helpers/engine_differential_runner.spl`)
- Structs: `DiffEngineConfigV1(engine_id, kind, binary_path, extra_args)`, `DiffEngineOutcomeV1(engine_id, binary_sha256, exit_code, normalized_stdout, stderr, artifact_sha256, duration_ms)`, `DiffComparisonReportV1(fixture_path, expected_exit, expected_stdout, parity_ok, mismatch_reason, outcomes)`.
- Normalization strips `\r` (Windows CRLF -> LF) and replaces temp output directory prefixes only; exit codes, semantic output lines, and event ordering remain exact.
- If an engine binary is missing or fails compilation before execution, `parity_ok` is `false` with explicit failure reason (zero silent interpreter fallback!).

---

## 3. Wave 2 Component Designs (`BOR-01..30`, Call-Scoped Pinning & Owned Lease)

### 3.1 Call-Scoped Runtime Pin Registry (`src/lib/nogc_sync_mut/ptr/pin.spl` or extension of `lease.spl`)
- Uses explicit per-handle pin counts (`g_pin_tokens`, `g_pin_counts`, `g_pin_dropped`) parallel to `weak.spl`/`lease.spl` (zero overhead when unused):
  - `pin_begin(token_id) -> i64`: increments pin depth for `token_id`; fails (`-1`) if already released/dropped.
  - `pin_end(token_id, pin_token) -> bool`: decrements pin depth; fails (`false`) on underflow or mismatched token.
  - `pin_can_drop(token_id) -> bool`: returns `false` while `pin_count > 0` (covering both FFI call active and reentrant synchronous callback!).
  - `with_pinned_foreign_call(token_id, action) -> Result<i64, text>`: pins before `action`, executes `action` (including reentrant callback checks), unconditionally unpins before returning either `Ok` or `Err`.
- Paired with compiler `55.borrow/borrow_check/borrow_graph.spl` & `call_loans.spl` checks (`MirCallOrigin.Foreign`) so compile-time rejection prevents unpinned/conflicting moves and runtime pin guards enforce exact acquire->pin->callback->unpin->drop ordering.

### 3.2 Owned Lease Imported Callback & Region Validation
- Verify/extend `src/compiler/35.semantics/param_effects/{callback_contracts,imported_callback_receipts,short_escape,infer}.spl`:
  - Imported synchronous callback contracts carry `(module_origin, symbol_name, callback_param_idx, region_mode)` through module summaries and `use mod.{fn as alias}` rebindings.
  - Ambiguous duplicate exports or missing contract receipts fail closed (`nogc_admission_verdict` error).
  - Returning, storing into a field/container/global, capturing into a retained closure/task, or holding across `await`/`yield` rejects at compile time.

---

## 4. Waves 3–6 Formal & Testing Designs

- **Wave 3 (`FE/HIR/TY/EF` + AST Property Suite):** Deterministic LCG PRNG generates typed arithmetic/branch/function ASTs (`seed = 20261214`), emits source, parses via `parse_full_frontend`, verifies normalized AST parity + alpha-renaming invariance, and verifies single-fault perturbations emit bounded errors.
- **Wave 4 (`MIR/OPT/CG/INT/RT/CACHE`):** P3 `rc.75` compiles standalone fixtures under `--opt-level=none` vs `--opt-level=standard` / `--opt-level=aggressive`; C ABI host harness compiled with `clang` verifies `i8` bool, `i64`/`f64` register+stack passing, and struct round-trips.
- **Wave 5 (`Lean 4.30.0`):** Every target theorem root in `src/verification/*` is checked via `lake build` + `#print axioms <root>`; audit gate rejects any occurrence of `sorryAx` or unapproved axioms, and compiles deliberate sabotaged mutant snippets expecting failure.
- **Wave 6 (`TLA+` + `FV2`):** All 12 `spec/tla/*.{tla,cfg}` specs declare `TypeOK` + safety invariants + finite `CONSTANTS`; guard-removal trace fixtures replay through `TlaActionMappingV1`, and `ScenarioPropertyRegistryV1` + `evaluate_property_binding_v1` verify 8-input freshness and writer/axiom completeness.
