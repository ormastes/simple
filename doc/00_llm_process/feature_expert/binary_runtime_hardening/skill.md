# Feature Expert — binary_runtime_pure_simple_hardening

Parent initiative unifying: SSpec binary reference (stacked layout), direct `rt_*` removal, C→Simple migration, shared HAL differential testing, and cross-language perf gates.

## Read first
- Research (frozen design): `doc/01_research/infra/sspec_binary/binary_sspec_rt_hardening_frozen_design_2026-08-18.md`
- Design: `doc/05_design/infra/sspec/binary_reference_stacked_design.md`
- Plan: `doc/03_plan/infra/binary_runtime_hardening/plan.md`
- Prior SSpec evidence design: `doc/05_design/infra/sspec/modern_sspec_typed_evidence_design.md`

## Non-negotiables for any agent working here
1. `reference Type` (resolved type, stacked default) is the only normal authoring path; `expect(actual).to_binary(expected)` is the only normal comparison.
2. Reserved ≠ don't-care. `reserved_zero/one` are checked; gray means `compare_mask = 0` under the current context only.
3. One comparator/evidence pipeline (`std.spec.binary` etc.). Never add a parallel binary diff/table helper — merge into the canonical owners.
4. No new direct `rt_*` in product code. Use the `std.*` semantic API or a sanctioned provider-only alias; the alias must be proven zero-cost by running in every lane (interpreter/JIT/AOT/native/bootstrap).
5. C removal requires: SSpec I/O differential evidence + independent oracle where available + perf verdict Faster/Equivalent (≤1.02 noise band; >2% regression = Fail).
6. Critical checkers emit measured counts, never a bare PASS; zero-scanned = ERROR.

## Canonical registries
`binary_reference_layouts.sdn`, `runtime_boundary_inventory.sdn`, `c_migration_inventory.sdn`, `cross_language_perf_results.sdn`, `binary_test_coverage.sdn` — one merge owner; Markdown lists are generated projections.

## Usage guide (goal 4/6, spec authors)
- `doc/07_guide/infra/sspec/binary_sspec_usage.md` — practical usage guide for
  `binary_layout.spl` (word-table vs plain assert, layout definition, exact
  `compare_word` precedence rules with line citations, reading a
  `stacked_compare_rows` failure, domain recipes, verified pitfalls). Read
  this before writing a new binary/protocol/cipher/register spec; it is the
  IMPLEMENTED surface (mask-aware comparator + stacked table), distinct from
  the not-yet-landed `reference Type` / `.to_binary()` authoring sugar in the
  design doc above.

## Landed so far (2026-08-18, updated end of session)
- Gate: `scripts/check/check-no-direct-rt.shs` — ratchet mode (baseline
  `scripts/check/no_direct_rt_baseline.txt` = **12821**, only goes down) +
  `--critical`/`SIMPLE_RT_CRITICAL=1` phase-A error mode (any forbidden site
  fails); FAIL prints fix-it guidance. Wired into
  `scripts/check/pre-push-conflict-tree-guard.shs` (line 837, "direct rt_*
  call-site ratchet"). Re-measured 2026-08-18 end of session: 14799 files
  scanned, 12829 forbidden product sites — **8 over the 12821 baseline,
  currently FAILING** — with 7817 allowed provider references (live numbers,
  reproduce with `sh scripts/check/check-no-direct-rt.shs`; do not trust a
  stale count here without re-running it).
- Comparator: `binary_layout.spl` `compare_word` (8/8 spec green,
  `binary_compare_spec.spl`).
- **Binary SSpec is now COMPLETE across domains** (goal 4/6): protocol
  (TCP/UDP/IPv4 — `binary_domains_spec.spl` +
  `binary_protocol_domains_spec.spl`), algorithm (SHA-256/CRC32 —
  `binary_algorithm_domains_spec.spl`), embedded (UART register bit-tables —
  `binary_embedded_domains_spec.spl`), and cipher/compress (pre-existing in
  `binary_domains_spec.spl`) — all under
  `test/01_unit/lib/common/spec/evidence/`. Plus a new DECLARATIVE generation
  layer, `src/lib/common/spec/evidence/format/layout_schema.spl`: a
  `WordLayout` declared once derives words/masks/labeled diffs instead of
  hand-building a `BinaryLayout` beside a separate policy list, with an SDN
  round-trip (`layout_to_sdn`/`layout_from_sdn`); proven parity-equal to the
  hand-built TCP fixture in
  `test/01_unit/lib/common/spec/evidence/binary_layout_schema_spec.spl`.
  Usage guide extended with a "Declarative layouts" section and the
  algorithm-domain `reserved_field`-vs-`dont_care` pitfall:
  `doc/07_guide/infra/sspec/binary_sspec_usage.md`.
- `gzip_validate` now verifies **CRC32 + ISIZE** trailer fields (fail-closed),
  closing the structural-only gap recorded in
  `doc/08_tracking/bug/gzip_validate_structural_only_no_crc_2026-08-18.md` —
  see `20bbf622e88 fix(gzip): verify CRC32 + ISIZE trailer in validation`.
- C-MIG-0001 (crc32_text): differential 5/5, regression 35/35, perf spec
  `test/05_perf/lib/crc32_text_c_vs_simple_perf_spec.spl` (interpreter-lane
  ceiling only; native parity pending). **C-MIG registry now runs through
  C-MIG-0027** (`char_from_code`, differential 6/6) — 588-line registry
  `doc/08_tracking/c_migration/c_migration_inventory.sdn`; C-MIG-0013 was
  deleted from the registry. See also the dispatch-dead C function audit
  (`9980d16801e docs(c-mig): dispatch-dead C function audit — 23 dead / 343
  live-other-lane`) and codegen-lane perf re-measures: base64url
  array-accumulator 44.7x -> **35.05x codegen lane, still OPEN**
  (C-MIG-0023), utf8 batched-ASCII fast path 16.6x -> **8.27x codegen lane,
  still OPEN** (C-MIG-0022), and the time-utils 3.18x anomaly **resolved as
  an ARTIFACT** of per-call clock-probe overhead, not a real JIT regression
  (`48500ace49d`). New Fix-test standard and C-migration test standard:
  `doc/03_plan/infra/binary_runtime_hardening/plan.md`.
- Track B (parallel-agent wave): rt_migration_cycle.shs `TB_TABLE` now has
  **20 symbol→wrapper rows** (time_now_unix_micros, file_exists,
  file_delete, env_get, getpid, process_run, file_copy, thread_sleep/
  sleep_ms, get_args, file_write/file_write_bytes, env_set, dir_exists,
  dir_create_all, file_append_text, process_is_running, dir_list, dir_walk,
  platform_name, hash_text); Track C (rt_file_read_text coalesced), Track D
  (text/bytes signature-exact).
- Compiler fixes proving the alias lane: strict-JIT fail-open closed;
  bare-assignment locals minted correctly (both in `src/compiler_rust`,
  deployed binary still needs rebuild+deploy to pick up the second).

## RT API groups (2026-09-06)

The migration now has a **group** axis, not just a per-symbol one. Every
`rt_*` API is registered in `config/api/api_registry.sdn` with its group,
lane, backing, migration class, typed alias and current direct call-site
count; `scripts/check/check-rt-api-groups.shs` (advisory,
`push-rt-api-groups`) fails a new ungrouped `rt_*` and any group whose sites
exceed the recorded floor. Policy:
`doc/04_architecture/runtime/rt_api/rt_api_group_policy.md`; measurements:
`doc/01_research/runtime/rt_api/rt_api_group_census_2026-09-06.md`.

Numbers worth keeping (base `ef8b58f3dab`, measured not estimated):

- **4168** registered symbols; lanes both=707 c-only=1182 rust-only=1371
  none=908. `lane` is **C/Rust**, not C/Simple — the Simple side is the
  `twin` column (46 rows).
- **180** groups (179 first-token families with >= 5 symbols, plus the
  residual `misc` at 427 symbols / 846 sites). The residual is **not** named
  `core` — `rt_core_*` is a real family.
- **6388** forbidden direct call sites under `src/` -> **1786** symbols ->
  **180** groups: a **35.5x** collapse. That ratio is the policy's whole
  justification. Highest leverage first: `enum` 179 sites/7 symbols,
  `bytes` 210/10, `env` 283/14, `time` 221/23.
- The old **~12948** figure is stale. `--roots src` measures 6230
  line-counted (baseline 7776, green); the new per-symbol census token-counts
  6388; forbidden + allowlisted = 12439.
- **48 of 180 groups are `unowned`** (no allowlisted provider). `--critical`
  is honestly RED on exactly that.
- **120 of 892 `rt_alias_map.sdn` entries** are neither defined nor called —
  probably stale alias rows, untouched.

Trap found and fixed on the way: the stdlib SDN parser could not read
`name |h1, h2|` tables at all, so `config/check/must_check_gates.sdn` parsed
to a bare string from Simple, and a `#` comment carrying a colon became a
real dict key. Both fixed in `src/lib/common/sdn/parser.spl`, pinned by
`test/01_unit/common/sdn_named_table_spec.spl`. Reader:
`src/lib/common/api_registry.spl`.
## rt_* dual-lane ratchet landmines (2026-09-06)
- `scripts/check/check-rt-dual-implementation-ratchet.shs` (push-blocking,
  baseline `scripts/check/rt_dual_implementation_baseline.txt`) freezes the
  set of `rt_*` symbols that have only one of the two lanes (Rust
  `src/compiler_rust/runtime/src/**` vs C `src/runtime/*.c`). It is a
  different gate from `check-dual-run-shadow.shs` (C/Simple twin).
- **The C lane is matched PER LINE via `rt_NAME(...) {`** (`:87`). A C
  signature that wraps across lines is invisible to it: `rt_mem_snapshot_record`
  is defined at `src/runtime/runtime.c:2078` with a wrapped signature and
  therefore sits in the baseline (`:1076`) as `rust-only`. **New C definitions
  must use a single-line signature** or the ratchet will not credit them.
- `SPL_HOSTED_UNAVAILABLE_WEAK` is `#undef`'d at `src/runtime/runtime_native.c:675`;
  a definition placed after that point must be strong, not weak.
- `2da5aa6ef2f` added the missing lane for four symbols:
  `rt_phase_profile_record` (C, `runtime.c`), `rt_to_int_dynamic` (Rust,
  `value_ops.rs`), `rt_vulkan_copy_u32_slots` (C, real slot copy),
  `rt_vulkan_readback_u32_checksum` (C, unavailable-fallback arm). This is
  lane parity for symbols that already exist, not license to add C — pure
  Simple first still applies (`../../layer_expert/runtime/skill.md`).

- Windows descriptor snapshots require the existing Windows 8 declarations
  before the first runtime translation-unit include. Preserve the early
  `_WIN32_WINNT` floor in `runtime_native.c` and newer caller selections;
  defining it only in a late header leaves `FILE_ID_INFO` unavailable under
  MinGW header guards. Verify both production include order and the standalone
  fd-stat selfcheck, without treating either as full runner qualification.

## Pure-Simple `simple_core` Ownership, Indexed Invocation Arrays, & Packed `[f64]` (2026-12-15)

- **Allocation generation & mutex serialization (`src/runtime/simple_core/core_array.spl`, `core_runtime_allocation_generation_linux_aarch64.spl`, `core_runtime_metadata_lock_linux_aarch64.spl`):** Slot-1 `array_registry_enter()`/`array_registry_leave()` serializes all `array_registry_head` and `snapshot_array_index` mutations on Linux AArch64 without overlapping slot-0 generation claim/cancel/finish (`core_runtime_allocation_generation_*`).
- **O(1) indexed invocation-array unlinking (TODO 1139):** Extended invocation array headers (`owner != 0`) allocate 56 bytes with predecessor pointer at `@48`, indexed by `snapshot_array_index` (`snapshot_array_find_locked` / `snapshot_array_owner_indexed`) inside the registry mutex so `unregister_array` / `array_discard_allocated` skip walking ordinary array churn.
- **Packed `[f64]` & `snapshot_owner`:** `core_array_ops.spl` / `core_array_query.spl` / `core_array_snapshot.spl` preserve packed float storage and fresh slice/concat ownership while passing `simple-core-array-ops-authority.shs` and `sffi-exact-pointer-write-abi.shs` (101 declarations).
