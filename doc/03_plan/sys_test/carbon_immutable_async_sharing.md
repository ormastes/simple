# System Test Plan (SPipe): `Immutable<T>` / `RevisionImmutable<T>` / `FrozenImmutable<T>` & `@support_async_immutable`

**Date:** 2026-12-08
**Feature Slug:** `carbon_immutable_async_sharing`
**Requirements:** [Feature](file:///home/yoon/dev/simple-carbon-immutable-async/doc/02_requirements/feature/carbon_immutable_async_sharing.md), [NFR](file:///home/yoon/dev/simple-carbon-immutable-async/doc/02_requirements/nfr/carbon_immutable_async_sharing.md)
**Architecture:** [carbon_immutable_async_sharing.md](file:///home/yoon/dev/simple-carbon-immutable-async/doc/04_architecture/compiler/carbon_immutable_async_sharing.md)
**Detail Design:** [carbon_immutable_async_sharing_design_v1.md](file:///home/yoon/dev/simple-carbon-immutable-async/doc/05_design/compiler/data/carbon_immutable_async_sharing_design_v1.md)
**Executable System Spec Path:** `test/03_system/compiler/data/carbon_immutable_async_sharing_spec.spl`
**Generated Manual Path:** `doc/06_spec/03_system/compiler/data/carbon_immutable_async_sharing_spec.md` (Markdown ONLY; zero `*_spec.spl` files under `doc/06_spec`)

---

## 1. SPipe Helper & Fail-Fast Placeholder Contract

Before any implementation lane starts, shared test helpers and manual-facing `step("...")` names are frozen here:

### 1.1 Built-In Matcher Constraint
Every assertion in unit, integration, and system specs MUST use **only** Simple's 8 built-in SPipe matchers:
- `to_equal`
- `to_be`
- `to_be_nil`
- `to_contain`
- `to_start_with`
- `to_end_with`
- `to_be_greater_than`
- `to_be_less_than`

No custom matchers, no `pass_todo`, no `expect(true).to_equal(true)`, and no empty `it` bodies are allowed.

### 1.2 Shared Setup, Action & Checker Helpers
All helpers live in `test/03_system/compiler/data/carbon_immutable_async_sharing_helpers.spl` (never under `doc/06_spec/`). During RED authoring before a lane lands, every unimplemented helper MUST fail fast using:
```simple
fn helper_not_implemented_v1(name: text):
    assert(false, "FAIL-FAST PLACEHOLDER: {name} is not implemented yet")
```

| Helper Name | Role | Inputs / Outputs | Fail-Fast Placeholder Rule |
|---|---|---|---|
| `setup_temp_sharing_workspace(tag: text)` | Setup | Returns isolated `(cache_root, work_dir)` under temp root | Must create fresh empty dir or `assert(false, ...)` |
| `setup_async_registry_wait_port(epoch: i64, capacity: i64)` | Setup | Returns `(NodeRegionTableV1, AsyncInitRegistryV1, AsyncInitWaitPortV1)` | `assert(false, ...)` until M1 lands |
| `setup_frozen_kind6_mmap(work_dir: text, rev: text, nodes: i64)` | Setup | Writes sealed `canonical_cache_codec_v1` kind id `6` / `.spab` / `FPT1` file and returns `(path, FrozenImmutablePinV1)` | `assert(false, ...)` until M2 lands |
| `setup_lsp_multi_rev_session(cache_root: text, max_pins: i64)` | Setup | Launches isolated SCV store + `simple_lsp_mcp` session bound to `scv_compile_snapshot_lease_pin_v1` | `assert(false, ...)` until M5 lands |
| `check_hir_diagnostic_codes(src: text, expected_codes: [text])` | Checker | Lowers source (including imported constructors & callables) with default-on gates and checks exact diagnostic codes via `to_contain` / `to_equal` | Never catches/swallows unexpected panic; asserts exact diagnostic codes |
| `check_phase_cell_oracle_parity(port: AsyncInitWaitPortV1, reg: AsyncInitRegistryV1, key: text)` | Checker | Asserts `AsyncInitWaitPortV1` outcome & waiters match `phase_cell_*_v1` (`node_lifecycle_contracts.spl`) | `assert(false, ...)` until M1 lands |
| `check_mmap_zero_copy_pss(path: text, pin: FrozenImmutablePinV1, workers: i64)` | Checker | Spawns `workers` child readers mapping `path` via `frozen_provider_mmap_attach_v1` / `PersistentMappedFileViewV1` and verifies digest, read parity, and `pss_savings_ratio_pct` | `assert(false, ...)` until M2 lands |
| `check_scv_pin_retained_after_gc(cache_root: text, pinned_revs: [text], unpinned_rev: text)` | Checker | Runs `scv_compile_snapshot_retain_newest_v2` and verifies pinned dirs exist while unpinned is evicted | Uses real `file_exists` / `dir_exists` checks |
| `cleanup_sharing_workspace(work_dir: text)` | Teardown | Unpins/unmaps and deletes temp workspace | Fails loudly if Win32/POSIX open mapping leaks |

---

## 2. Manual-Facing `step("...")` Scenarios (Scenario Checklist)

Each system test case MUST invoke these exact `step("...")` descriptions so the generated Markdown manual under `doc/06_spec/03_system/compiler/data/carbon_immutable_async_sharing_spec.md` is self-explanatory:

| ID | Acceptance Scope | Exact `step("...")` Sequence | Built-In Matcher Assertions |
|---|---|---|---|
| **IAS-01** (`IMM-01`, `IMM-02`, `REQ-IAS-001`) | `Immutable<T>` read-only projection, `.immutable()`, `.frozen_copy()`, & `me` rejection | 1. `step("Create mutable node and project a transitive Immutable<T> live view via .immutable()")`<br>2. `step("Reject direct field write, nested index write, and me method call on Immutable<T> with E_IMMUTABLE_WRITE")`<br>3. `step("Mutate backing owner via mutable alias and verify live Immutable<T> observes updated field")` | `diags.to_contain("E_IMMUTABLE_WRITE")`; `live_after.to_equal(expected_val)` |
| **IAS-02** (`P1`, `ATTR-01`, `ATTR-04`, `REQ-IAS-002`) | Default-on required init, imported constructors (`sites_unjudged == 0`), & `# DESUGARED` cleanliness | 1. `step("Compile local and imported constructors with omitted non-optional field under default settings")`<br>2. `step("Verify E_ATTR_REQUIRED_UNINIT error is emitted with explicit value/default fix and sites_unjudged == 0")`<br>3. `step("Verify compiler census on migrated src/compiler modules reports 0 E_ATTR_REQUIRED_UNINIT rows")` | `codes.to_contain("E_ATTR_REQUIRED_UNINIT")`; `sites_unjudged.to_equal(0)`; `compiler_rows.to_equal(0)` |
| **IAS-03** (`ASY-01..05`, `REQ-IAS-003`) | `@support_async_immutable`, `E_INIT_CAPABILITY_ESCAPE`, statement `await`, & view readiness | 1. `step("Reject var local, mut parameter, me self, Ref view, and mutable closure passed to async_init with E_INIT_CAPABILITY_ESCAPE")`<br>2. `step("Accept val immutable snapshot passed to async_init on @support_async_immutable class")`<br>3. `step("Reject unawaited pending field read including through Immutable<T> view and exported callables with E_ATTR_NOT_READY")`<br>4. `step("Verify statement-start await local.field proves subsequent reads ready without E_ATTR_NOT_READY")` | `codes.to_contain("E_INIT_CAPABILITY_ESCAPE")`; `codes.to_contain("E_ATTR_NOT_READY")`; `ready_errs.len().to_equal(0)` |
| **IAS-04** (`ASY-06..08`, `C4`, `REQ-IAS-004`) | `AsyncInitRegistryV1` + `AsyncInitWaitPortV1`, fiber/thread wakeup, cycle & terminal attempt fence | 1. `step("Verify synchronous type without @support_async_immutable allocates 0 AsyncInitRegistryV1 slots")`<br>2. `step("Park N concurrent fiber and thread waiters via AsyncInitWaitPortV1 and publish once via permit")`<br>3. `step("Verify all waiters wake in parity with phase_cell_*_v1 and terminal failed attempt rejects stale retry")`<br>4. `step("Inject dependency cycle A -> B -> A and verify E_ASYNC_INIT_CYCLE is returned pre-park without hang")`<br>5. `step("Submit stale-epoch and retired-node permit and verify E_ASYNC_INIT_STALE refusal")` | `sync_slots.to_equal(0)`; `woken_count.to_equal(n_waiters)`; `cycle_err.to_start_with("E_ASYNC_INIT_CYCLE")`; `stale_err.to_start_with("E_ASYNC_INIT_STALE")` |
| **IAS-05** (`IMM-04`, `REV-02`, `REQ-IAS-005`) | Dual SDN (`frozen_immutable_codec_v1`) + `canonical_cache_codec_v1` kind id `6` `MAP_SHARED` cross-process | 1. `step("Verify canonical SDN round-trip and tamper/schema/type-arg/stale-rev fail-closed errors")`<br>2. `step("Encode 10K-node kind id 6 / .spab / FPT1 blob and map read-only across 4 child worker processes")`<br>3. `step("Verify identical AST/HIR/TLDR reads across all processes with zero deserialized copies and >= 60% PSS savings")`<br>4. `step("Flip 1 byte in mapped header/seal and verify E_FROZEN_TAMPERED refusal")` | `worker_parity.to_equal(true)`; `pss_savings_pct.to_be_greater_than(59)`; `tamper_err.to_start_with("E_FROZEN_TAMPERED")` |
| **IAS-06** (`IMM-03`, `REV-01`, `REQ-IAS-006`) | Multi-revision LSP `RevisionImmutable<T>` bound to `scv_compile_snapshot_lease_pin_v1` | 1. `step("Open documents at revisions rev_a, rev_b, rev_c and pin via scv_compile_snapshot_lease_pin_v1 in one process")`<br>2. `step("Run scv_compile_snapshot_retain_newest_v2 with max_keep=1 while rev_a and rev_b remain pinned")`<br>3. `step("Verify rev_a and rev_b remain readable and intact while unpinned rev_c is reclaimed")`<br>4. `step("Verify exceeding SIMPLE_SCV_PIN_MAX returns bounded refusal with scv_compile_snapshot_pin_warning_v1")`<br>5. `step("Release rev_a pin via scv_compile_snapshot_lease_unpin_v1 and verify retention reclaims rev_a on POSIX and Windows")` | `dir_exists(rev_a_dir).to_equal(true)`; `dir_exists(rev_b_dir).to_equal(true)`; `dir_exists(rev_c_dir).to_equal(false)`; `over_cap.is_err().to_equal(true)`; `dir_exists(rev_a_after_unpin).to_equal(false)` |
| **IAS-07** (`PERF-01`, `PERF-02`, `REQ-IAS-007`) | AST/HIR/TLDR adoption & Default-On Rule budget verification | 1. `step("Compile benchmark fixture with @support_async_immutable enabled on AstPoolSnapshotV1, HirColumnArenaV1, and GenericTemplateEntryV1")`<br>2. `step("Verify byte-identical HIR/MIR digests, <= 1.5% compile wall-time delta, and <= 2.0% peak RSS delta")` | `digest_match.to_equal(true)`; `wall_delta_pct.to_be_less_than(1.6)`; `rss_delta_pct.to_be_less_than(2.1)` |

---

## 3. Execution Matrix & Qualification Gate

| Lane | Command | Required Platform |
|---|---|---|
| Interpreter Unit/Integration | `SIMPLE_LIB=src bin/simple test test/01_unit/compiler/hir/required_field_init_v1_spec.spl test/01_unit/compiler/data/async_init_wait_port_v1_spec.spl test/01_unit/compiler/cache/verified_cas_kind_registry_v1_spec.spl test/01_unit/compiler/cache/rev02_frozen_kind6_mmap_spec.spl test/01_unit/lib/scv/rev01_pinned_revision_lease_spec.spl --mode=interpreter` | Linux + Windows |
| System Acceptance (SPipe) | `SIMPLE_LIB=src bin/simple test test/03_system/compiler/data/carbon_immutable_async_sharing_spec.spl` | Linux + Windows |
| Native Runtime Self-Check | `rt_file_view_selfcheck` + `rt_phase_cell_wait_selfcheck` (`src/runtime/test/rt_phase_cell_wait_selfcheck.c`) | Linux + Windows |
| Slim-Core Closure Ratchet | `SIMPLE_LIB=src bin/simple test test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl` (`DEFAULT_COMPOSITION_CLOSURE_CEILING = 26`, `CLI_MAIN_CLOSURE_CEILING = 1669`) | Linux + Windows |
| Doc / Env Guard Audits | `sh scripts/audit/direct-env-runtime-guard.shs --working && sh scripts/build/build-carbon-libs.shs --check-versions && find doc/06_spec -name '*_spec.spl' | wc -l` | Both (must print `0` for `*_spec.spl`) |
