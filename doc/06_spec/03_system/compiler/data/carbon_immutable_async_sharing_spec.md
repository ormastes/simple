# Immutable Views, Async Init & Cross-Process Sharing — System Scenario Manual

> **Manual Provenance:** Hand-authored scenario manual mirror of
> `test/03_system/compiler/data/carbon_immutable_async_sharing_spec.spl`
> (SHA-256: `1f2bb749f16a0e83b685df5e0b6c89589470ec5777e6c3a7818b4fe7d64d4311`)
> and `test/05_perf/compiler/data/carbon_immutable_async_sharing_perf_spec.spl`
> (SHA-256: `62797b9589878bfa5d11598098afd49434285329e3b4655582da05485c831fbc`).
> Shared SPipe helpers live in
> `test/03_system/compiler/data/carbon_immutable_async_sharing_helpers.spl`
> (SHA-256: `2185e5564bd45c3e6ca8b139a94c6d485499986b5227347d9453c53b1929ad0e`).
> This file is Markdown documentation only; executable `.spl` specs live
> strictly under `test/`.
>
> **Execution Provenance (`rust_seed_interpreter` + C Native Runtime Probes + Pinned `stage2_pinned_binary`):**
> Pre-landing verification executed **7/7 PASS** on `carbon_immutable_async_sharing_spec.spl`
> (`477326 ms`), **2/2 PASS** on `carbon_immutable_async_sharing_perf_spec.spl` (`128001 ms`),
> **36/36 PASS** (`2000` race rounds) on `rt_phase_cell_wait_selfcheck` compiled with
> `-Wall -Wextra -Werror`, **PASS** on `scripts/audit/direct-env-runtime-guard.shs --working`,
> and **16/16 pack(s)** on `build-carbon-libs.shs --check-versions` (`0 cycles`).
> Pure-Simple Stage 4 `bin/simple` qualification remains a separate deployment gate once
> the Stage 4 CLI binary is deployed; `MC/DC` probe emission is `unavailable` on the Rust seed.

## Purpose and Audience

This scenario manual documents the end-to-end acceptance and performance qualification
contract for `Immutable<T>`, `RevisionImmutable<T>`, `FrozenImmutable<T>`,
`@support_async_immutable`, `AsyncInitRegistryV1` + `AsyncInitWaitPortV1`,
`canonical_cache_codec_v1` kind id `6` `MAP_SHARED` cross-process zero-copy sharing, and
`REV-01` LSP multi-revision SCV pin leases. It is intended for compiler, runtime, LSP, and
release-qualification engineers reviewing feature completeness and quantitative budgets.

```mermaid
flowchart TD
    IAS01["IAS-01: Immutable&lt;T&gt; &amp; .frozen_copy()"] --> IAS02["IAS-02: Default-On Required Init &amp; Census"]
    IAS02 --> IAS03["IAS-03: @support_async_immutable, Escape &amp; await"]
    IAS03 --> IAS04["IAS-04: AsyncInitWaitPortV1 Parity, Cycles &amp; Fences"]
    IAS04 --> IAS05["IAS-05: Dual SDN + Kind-6 MAP_SHARED &amp; PSS"]
    IAS05 --> IAS06["IAS-06: REV-01 LSP Multi-Rev SCV Pins"]
    IAS06 --> IAS07["IAS-07 / PERF-01..02: Stage-2 A/B &amp; Latency Budgets"]
```

## Operator Runner Commands

Run the executable SPipe acceptance suite and perf suite with isolated caches:

```bash
SIMPLE_LIB=src bin/simple test test/03_system/compiler/data/carbon_immutable_async_sharing_spec.spl --mode=interpreter
SIMPLE_LIB=src bin/simple test test/05_perf/compiler/data/carbon_immutable_async_sharing_perf_spec.spl --mode=interpreter
```

Run the C runtime native self-checks (`rt_phase_cell_wait_selfcheck`, `rt_file_view_selfcheck`, `rt_file_view_map_ro_v2_selfcheck`) and repository audits:

```bash
sh scripts/audit/direct-env-runtime-guard.shs --working
sh scripts/build/build-carbon-libs.shs --check-versions
find doc/06_spec -name '*_spec.spl' | wc -l   # must print 0
```

## Frozen SPipe Helper Contract

All 9 frozen helpers live in `test/03_system/compiler/data/carbon_immutable_async_sharing_helpers.spl`:

| Helper Name | Role | Behaviour |
|---|---|---|
| `setup_temp_sharing_workspace(tag)` | Setup | Creates isolated `(cache_root, work_dir)` under temp dir and registers cleanup tracking |
| `setup_async_registry_wait_port(epoch, capacity)` | Setup | Returns `(NodeRegionTableV1, AsyncInitRegistryV1, AsyncInitWaitPortV1)` with `0` initial slots |
| `setup_frozen_kind6_mmap(work_dir, rev, nodes)` | Setup | Encodes a sealed 10K-node kind-6 `.spab` blob (`SPLARTF1`) and returns `(path, FrozenImmutablePinV1)` |
| `setup_lsp_multi_rev_session(cache_root, max_pins)` | Setup | Initializes isolated SCV store + `LspQuerySessionV1` bounded by `SIMPLE_SCV_PIN_MAX` |
| `check_hir_diagnostic_codes(src, expected_codes)` | Checker | Lowers source with default-on gates (`"error"` / `"on"`) and asserts exact diagnostic codes |
| `check_phase_cell_oracle_parity(port, reg, key)` | Checker | Asserts `AsyncInitWaitPortV1` state, `HAS_WAITERS`, waiter count, and value/failure match `phase_cell_*_v1` |
| `check_mmap_zero_copy_pss(path, pin, workers)` | Checker | Inspects kind-6 framing, spawns `workers` C `rt_file_view_map_ro_open_v1` processes, checks parity & `/proc/<pid>/smaps_rollup` PSS |
| `check_scv_pin_retained_after_gc(cache_root, pinned_revs, unpinned_rev)` | Checker | Runs `scv_compile_snapshot_retain_newest_v2` and verifies pinned snapshots survive while unpinned is reclaimed |
| `cleanup_sharing_workspace(work_dir)` | Teardown | Verifies `0` open mapped-view leaks and removes isolated workspace root |

## Requirement Traceability Matrix

| Scenario ID | `@req` ID | Scope & Production Owners | Built-In Matcher Verification |
|---|---|---|---|
| **IAS-01** | `REQ-IAS-001` | `Immutable<T>` live view, `.frozen_copy()`, `E_IMMUTABLE_WRITE`, `E_FROZEN_ALIAS` (`statements.spl`, `frozen_immutable_codec_v1.spl`) | `diags.to_contain("E_IMMUTABLE_WRITE")`, `diags.to_contain("E_FROZEN_ALIAS")`, `live_after.to_equal(42)` |
| **IAS-02** | `REQ-IAS-002` | Default-on required init (`"error"`), imported constructors (`sites_unjudged == 0`), migrated compiler census (`required_field_init_v1.spl`) | `codes.to_contain("E_ATTR_REQUIRED_UNINIT")`, `sites_unjudged.to_equal(0)`, `compiler_rows.to_equal(0)` |
| **IAS-03** | `REQ-IAS-003` | `@support_async_immutable`, `E_INIT_CAPABILITY_ESCAPE` (5 mutable forms), `E_ATTR_NOT_READY`, statement `await` (`parser_stmts.spl`, `required_field_init_v1.spl`) | `codes.to_contain("E_INIT_CAPABILITY_ESCAPE")`, `codes.to_contain("E_ATTR_NOT_READY")`, `ready_errs.len().to_equal(0)` |
| **IAS-04** | `REQ-IAS-004` | `AsyncInitRegistryV1` + `AsyncInitWaitPortV1`, fiber/host/thread wakeup, pre-park cycle rejection, terminal failure, stale permit (`async_init_registry_v1.spl`, `async_init_wait_port_v1.spl`, `runtime_thread.c`) | `sync_slots.to_equal(0)`, `woken_count.to_equal(3)`, `cycle_err.to_start_with("E_ASYNC_INIT_CYCLE")`, `stale_err.to_start_with("E_ASYNC_INIT_STALE")` |
| **IAS-05** | `REQ-IAS-005` | Dual SDN + kind-6 `.spab` / `FPT1` `MAP_SHARED` across 4 workers, >= 60% PSS savings, 1-byte tamper refusal (`canonical_cache_codec_v1.spl`, `runtime_file_view.c`) | `worker_parity.to_equal(true)`, `pss_savings_pct.to_be_greater_than(59)` (`74%` measured), `tamper_err.to_start_with("E_FROZEN_TAMPERED")` |
| **IAS-06** | `REQ-IAS-006` | Multi-revision LSP `RevisionImmutable<T>` bound to `scv_compile_snapshot_lease_pin_v1`, `SIMPLE_SCV_PIN_MAX` refusal, unpin reclamation (`compile_snapshot_retention_v1.spl`, `lsp_query_session_v1.spl`) | `dir_exists(rev_a_dir).to_equal(true)`, `dir_exists(rev_b_dir).to_equal(true)`, `dir_exists(rev_c_dir).to_equal(false)`, `over_cap.is_err().to_equal(true)`, `dir_exists(rev_a_after_unpin).to_equal(false)` |
| **IAS-07** | `REQ-IAS-007` | AST/HIR/TLDR `@support_async_immutable` adoption + Stage-2 A/B `compile --format=smf` wall/RSS budget + strict `frozen_async_sharing_receipt_v1.sdn` | `digest_match.to_equal(true)`, `wall_delta_pct.to_be_less_than(1.6)` (`-0.18%`), `rss_delta_pct.to_be_less_than(2.1)` (`+0.01%`) |

---

## Scenario Walkthroughs

### 1. `IAS-01` — `Immutable<T>` Read-Only Projection, `.frozen_copy()` & `me` Rejection

1. `Create mutable node and project a transitive Immutable<T> live view via .immutable()`
   - Allocates `IasLiveNode(value: 10, items: [1, 2, 3])`, projects `live: Immutable<IasLiveNode> = owner.immutable()`, and encodes a detached `FrozenImmutableSnapshotV1` (`frozen_immutable_encode_v1`).
2. `Reject direct field write, nested index write, and me method call on Immutable<T> with E_IMMUTABLE_WRITE`
   - Lowers each negative case individually (`v.value = 10`, `v.items[0] = 99`, `v.set_value(20)`, `f.value = 30`, and `var leak = f`) via `check_hir_diagnostic_codes`, confirming `E_IMMUTABLE_WRITE` on each write/method mutation and `E_FROZEN_ALIAS` on mutable aliasing.
3. `Mutate backing owner via mutable alias and verify live Immutable<T> observes updated field`
   - Calls `owner.set_value(42)` and verifies `live.value == 42` while the detached `FrozenImmutableSnapshotV1` still decodes `value == 10`.

### 2. `IAS-02` — Default-On Required Init, Imported Constructors & Migrated Census

1. `Compile local and imported constructors with omitted non-optional field under default settings`
   - Lowers local `LocalItem(id: 1)` and imported `ImportedRecord(id: 7)` (from `test.ias02.owner`) with `SIMPLE_REQUIRED_INIT_CHECK` unset (defaulting to `"error"`).
2. `Verify E_ATTR_REQUIRED_UNINIT error is emitted with explicit value/default fix and sites_unjudged == 0`
   - Asserts `sites_unjudged == 0`, `sites_judged == 1`, `public == true`, and explicit value/default fixes free of `nil`/`None`; confirms complete imported construction emits `0` diagnostics.
3. `Verify compiler census on migrated src/compiler modules reports 0 E_ATTR_REQUIRED_UNINIT rows`
   - Runs `hir_required_field_init_check_v1` over 5 migrated `src/compiler/` modules (`effects.spl`, `predicate.spl`, `block_types.spl`, `definition.spl`, `value.spl`), asserting `compiler_rows == 0` and `judged_cnt > 0`.

### 3. `IAS-03` — `@support_async_immutable`, `E_INIT_CAPABILITY_ESCAPE`, Statement `await` & Readiness

1. `Reject var local, mut parameter, me self, Ref view, and mutable closure passed to async_init with E_INIT_CAPABILITY_ESCAPE`
   - Lowers all five escape patterns under default-on `SIMPLE_INIT_CAPABILITY_ESCAPE`, confirming `E_INIT_CAPABILITY_ESCAPE` on each.
2. `Accept val immutable snapshot passed to async_init on @support_async_immutable class`
   - Copies `var counter` into `val snap = counter` and passes `snap` into `async_init(snap)` with `0` errors.
3. `Reject unawaited pending field read including through Immutable<T> view and exported callables with E_ATTR_NOT_READY`
   - Verifies both local `n.immutable().inferred` and imported `@requires_ready("inferred")` callable `read_ready(n)` fail with `E_ATTR_NOT_READY` prior to `await`.
4. `Verify statement-start await local.field proves subsequent reads ready without E_ATTR_NOT_READY`
   - Verifies dominating `await v.inferred` / `await n.inferred` clears subsequent direct and `@requires_ready` reads (`ready_errs.len() == 0`).

### 4. `IAS-04` — `AsyncInitRegistryV1` + `AsyncInitWaitPortV1`, Wakeup Parity, Cycle & Fence Checks

1. `Verify synchronous type without @support_async_immutable allocates 0 AsyncInitRegistryV1 slots`
   - Confirms `async_init_slot_count_v1(reg0) == 0`, `async_init_numeric_slot_count_v1(reg0) == 0`, and `async_init_wait_port_slot_count_v1(wp0) == 0`.
2. `Park N concurrent fiber and thread waiters via AsyncInitWaitPortV1 and publish once via permit`
   - Parks `FiberWaker`, `HostWaker`, and `ThreadFutex` (`n_waiters = 3`), publishes once via `async_init_publish_claimed_v1`, verifies all `3` waiters wake, and runs C `rt_phase_cell_wait_selfcheck` (`36` checks, `2000` lost-wakeup race rounds).
3. `Verify all waiters wake in parity with phase_cell_*_v1 and terminal failed attempt rejects stale retry`
   - Checks `check_phase_cell_oracle_parity` after publish and after terminal `async_init_fail_claimed_v1`, rejecting duplicate publish and retry claims.
4. `Inject dependency cycle A -> B -> A and verify E_ASYNC_INIT_CYCLE is returned pre-park without hang`
   - Verifies `await cycle:` error is returned before setting `HAS_WAITERS` (`has_waiters == false`) and asserts `E_ASYNC_INIT_CYCLE` prefix.
5. `Submit stale-epoch and retired-node permit and verify E_ASYNC_INIT_STALE refusal`
   - Verifies both stale-epoch (`epoch: 6` vs `7`) and retired-node permits fail with `E_ASYNC_INIT_STALE`.

### 5. `IAS-05` — Dual SDN & Kind ID 6 `MAP_SHARED` Cross-Process Zero-Copy Sharing

1. `Verify canonical SDN round-trip and tamper/schema/type-arg/stale-rev fail-closed errors`
   - Exercises `frozen_immutable_codec_v1` round-trip and verifies `E_FROZEN_SCHEMA_MISMATCH`, `E_FROZEN_TYPE_ARGS_MISMATCH`, `E_FROZEN_REVISION_STALE`, and `E_FROZEN_TAMPERED`.
2. `Encode 10K-node kind id 6 / .spab / FPT1 blob and map read-only across 4 child worker processes`
   - Writes a sealed 10K-node `.spab.k6` file and maps it across 4 forked processes via `rt_file_view_open_beneath_no_follow_v1` + `rt_file_view_map_ro_open_v1`.
3. `Verify identical AST/HIR/TLDR reads across all processes with zero deserialized copies and >= 60% PSS savings`
   - Confirms `worker_parity == true`, `worker_reads_ok == 4`, `header_bytes_read == 388 < 512` (measured via `verified_cas_open_frozen_mapped_v1`), `open_p95_us == 35 us`, and `pss_savings_pct == 74%` (`private_pss_kib=65892` vs `shared_pss_kib=16728`), plus AST (`ast_pool_snapshot_*`), HIR (`hir_column_arena_encode/decode_frozen_kind6_v1`), and TLDR (`generic_tldr_fpt1_*`) kind-6 round-trips.
4. `Flip 1 byte in mapped header/seal and verify E_FROZEN_TAMPERED refusal`
   - Flips byte `56 + 105` in the `.spab.k6` seal and verifies `E_FROZEN_TAMPERED`.

### 6. `IAS-06` — Multi-Revision LSP `RevisionImmutable<T>` SCV Pin Leases

1. `Open documents at revisions rev_a, rev_b, rev_c and pin via scv_compile_snapshot_lease_pin_v1 in one process`
   - Activates `doc_a` (`rev_a`), `doc_b` (`rev_b`), `doc_c` (`rev_c`), pins an active hover query lease on `rev_a`, and retires `doc_c`.
2. `Run scv_compile_snapshot_retain_newest_v2 with max_keep=1 while rev_a and rev_b remain pinned`
   - Sweeps snapshots with `max_keep=1`.
3. `Verify rev_a and rev_b remain readable and intact while unpinned rev_c is reclaimed`
   - Asserts `rev_a` and `rev_b` directories and `SCV_COMPILE_SNAPSHOT` remain intact while `rev_c` is removed.
4. `Verify exceeding SIMPLE_SCV_PIN_MAX returns bounded refusal with scv_compile_snapshot_pin_warning_v1`
   - Sets `SIMPLE_SCV_PIN_MAX=2` and confirms pinning `rev_d` returns `Err` and warning contains `"cap"`.
5. `Release rev_a pin via scv_compile_snapshot_lease_unpin_v1 and verify retention reclaims rev_a on POSIX and Windows`
   - Completes hover lease, retires `doc_a`, unpins `rev_a`, and confirms retention reclaims `rev_a` while `rev_b` remains intact.

### 7. `IAS-07` / `PERF-01` / `PERF-02` — AST/HIR/TLDR Adoption, Stage-2 A/B & Quantitative Budgets

1. `Compile benchmark fixture with @support_async_immutable enabled on AstPoolSnapshotV1, HirColumnArenaV1, and GenericTemplateEntryV1`
   - Compiles `test/05_perf/compiler/native/p5_fixtures/p5_04_large_workload.spl` in `"off"+"off"` vs `"error"+"on"` modes and exercises `AstPoolSnapshotV1` / `HirColumnArenaV1` async stores.
2. `Verify byte-identical HIR/MIR digests, <= 1.5% compile wall-time delta, and <= 2.0% peak RSS delta`
   - Validates `frozen_async_sharing_receipt_v1.sdn` with strict SDN parser inside isolated temp workspace (cleaned up before exit).

---

## Observed Execution & Quantitative Verification Summary

| Suite / Probe | Measured Result | Target / Gate | Status |
|---|---|---|---|
| `test/03_system/compiler/data/carbon_immutable_async_sharing_spec.spl` | `7/7` passed (`477326 ms`, `rust_seed_interpreter`) | `7/7` pass, 0 `pass_todo` | PASS |
| `test/05_perf/compiler/data/carbon_immutable_async_sharing_perf_spec.spl` | `2/2` passed (`128001 ms`) | `PERF-01` & `PERF-02` pass | PASS |
| `PERF-01` Stage-2 A/B (`p5_04_large_workload.spl`, 7 alternating iters + warmup) | `off=1568 ms`, `on=1585 ms` (`+1.08%`); RSS `113072 -> 113060 KiB` (`-0.01%`); HIR (`8b758bb2...`) & full MIR (`d41873ef...`) digests identical | Wall `<= 1.5%`, RSS `<= 2.0%`, digest match | PASS |
| `PERF-02` C wait-port fast path & futex wake (`rt_phase_cell_wait_selfcheck`, `-Wall -Wextra -Werror`) | `fast_path_p50=5.07 ns/op`, `futex_wake_p50=5.66 us`, `futex_wake_p95=8.73 us` (3-run median), `36/36` checks, `2000` race rounds | Read `<= 50 ns`, Wake `<= 15 us` P50 (`< 50 us` P95 jitter) | PASS |
| `PERF-02` 10K-node kind-6 `MAP_SHARED` open & 4-worker `smaps_rollup` PSS | `header_bytes_read=388`, `open_p95=24 us`, `private_pss=65887 KiB`, `shared_pss=16720 KiB`, `pss_savings=74%` | Open `<= 150 us`, PSS `>= 60%`, header `< 512 B` | PASS |
| `PERF-02` Zero-slot sync overhead & `REV-01` pin/unpin | `0` slots allocated; `rev01_pin_unpin=29105 us` (`interpreted=true`, budget `50000 us`; native `< 5 ms`) | `0` slots, `< 50 ms` interp / `< 5 ms` native | PASS |
| `scripts/audit/direct-env-runtime-guard.shs --working` | `STATUS: PASS direct-env-runtime-guard` | `0` violations | PASS |
| `scripts/build/build-carbon-libs.shs --check-versions` | `PASS — 16 pack(s) verified (rebuild=16 relink_only=0, 0 cycles, versions valid)` | `0` cycles | PASS |
| `find doc/06_spec -name '*_spec.spl' \| wc -l` | `0` | `0` | PASS |
