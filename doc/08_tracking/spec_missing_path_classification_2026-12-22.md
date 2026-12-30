# Spec Missing-Path Classification — TODO #1467 (2026-12-22, lane fc-e)

- **Row:** `todo:1467` (P2, testing) — "Resolve the remaining integration path
  audit findings… Investigate missing MIR destination and PostgreSQL scalar
  dispatch owners separately."
- **Linked bug:** `specs_assert_against_nonexistent_product_paths_2026-08-10`
  (`scripts/check/check-spec-missing-path-vacuity.shs`).
- **Base:** `origin/release/1.0.0` @ `fac1cdbbf3a` (worktree
  `.claude/worktrees/fc-e`).
- **Scope:** host-side classification of every missing-path reference at HEAD.
  **No spec or product file was modified.** Repair, owner decisions and all
  deployed-tool verification remain open (NEEDS-RUNTIME / owner action).

## Headline counts (fresh full-corpus scan, this lane)

`sh scripts/check/check-spec-missing-path-vacuity.shs` (selftest 7/7 OK first):

```
FAIL -- 26562 specs checked, 388 missing-path references   (exit 1)
```

- 2026-12-18 (linux_aarch64_gb10): 26164 specs / **326** references.
- 2026-12-22 (this lane, Windows Git Bash): 26562 specs / **388** references.
- **+62 references in 4 days** — the audit is still growing, not draining.
- 388 pairs = **161 distinct missing paths** cited by **202 distinct specs**.

## Category A — deployed binaries (228 pairs, 59%): expected-absent artifacts

Paths under `bin/` (192: `bin/simple`, `bin/simple.exe`, `bin/local/simple`,
`bin/simple_mcp_server`, `bin/simple_lsp_mcp_server`, 6 per-platform
`bin/release/*/` trees) and `src/compiler_rust/target/{bootstrap,release}/simple`
(36). These are the deployed-tool entrypoints the specs exercise; a fresh
checkout has none of them. Most referencing specs guard with `file_exists` and
skip — but per the checker's own contract, a *negative* leg on a missing path
passes vacuously, so each of these is only safe while its spec never asserts
absence/negative content on the binary. **Disposition: not repairable in
source; collapses to the deployed-binary admission rows** (e.g. todo 725,
jit-loader-acceptance rows). No owner split needed.

## Category B — generated build outputs (40 pairs): produced by build lanes

`examples/09_embedded/**` `.elf` / generated `_smoke.s` images (~35) and
`tools/{paint,layout,composite}_diff/out/summary.txt`, `tools/tls_test_server`
(5, gitignored output). Specs read artifacts that an embedded/RISC-V/GHDL build
lane must produce first (matches rows 416, baremetal/GHDL lanes).
**Disposition: NEEDS-RUNTIME / build-lane produce-then-verify; no source repair.**

## Category C — genuinely missing paths (120 pairs): the real audit surface

### C1. Missing `src/` product files (82 pairs; 75 distinct paths)

Owner clusters (specs → missing path):

| Cluster | Refs | Missing paths | Owner lane | Note |
|---|---:|---|---|---|
| MIR destination source contracts | 8 | `src/compiler/20.hir/hir_lowering/hir_destination_{graph,registry}.spl`, `src/compiler/50.mir/_MirLowering/hir_destination_{dispatch,function_emit,module_lifetime,receipt,stmt_emit,types,validation}.spl` (cited by `test/01_unit/compiler/mir/hir_destination_{mir_consumer,terminal_lease}_source_spec.spl`, `rt_hal_pure_zero_overhead_source_spec.spl`) | compiler MIR lowering | **Row 1467's named investigation.** No `hir_destination*` file exists anywhere under `src/compiler/` at HEAD; last history touch is the share-history squash `a8244005f9b`. Specs read absent sources → contract legs vacuous. |
| PostgreSQL scalar dispatch | 10 | `src/lib/nogc_sync_mut/database/postgres_mimic/{database_owner,dispatch_gate}.spl`, `src/lib/nogc_async_mut/database/postgres_mimic/{scalar_dispatch_adapter,scalar_frontend,scalar_runtime_abi,scalar_worker_config}.spl`, `src/runtime/test/rt_pg_dispatch_port_shutdown_selfcheck.c` (cited by 6 `test/01_unit/lib/database/postgres_mimic_*_spec.spl`) | database (postgres_mimic) | **Row 1467's named investigation.** `postgres_mimic/` exists in both runtimes but contains only connection/wire/scalar_{config,control,limits} files — the scalar-dispatch layout the specs cite was never landed (or was removed). |
| sosix runtime unification futures | 5 | `src/lib/{gc_async_mut,gc_sync_mut,nogc_sync_mut,nogc_async_mut}/src/future.spl`, `src/os/sosix/io.spl` (all from `sosix_runtime_unification_acceptance_spec.spl`) | sosix unification | Matches blocked rows 187-191; the four-runtime `future.spl` seam is not implemented. |
| context/scope hooks | 5 | `src/compiler/15.blocks/{context_block,nested_scope_block}.spl`, `src/lib/common/{context_scope,spec/scope_hook}.spl`, `src/lib/nogc_sync_mut/{context_scope,io/context_hook}.spl` (from `test/feature/usage/context_blocks_spec.spl`) | language/blocks | Whole feature dir absent; spec is one of the scanner's original Q24-family findings. |
| interpreter eval methods | 2 | `src/compiler/10.frontend/core/interpreter/eval_methods.spl` | compiler frontend/interpreter | |
| OS kernel scheduler evidence | 4 | `src/os/kernel/ipc/spawn_packet_admission_v1.spl` (×2 specs), `src/os/kernel/ipc/syscall_web_startup_evidence.spl`, `src/os/kernel/scheduler/web_launch_evidence_registry_v1.spl` | SimpleOS kernel | |
| C runtime units | 3 | `src/runtime/runtime_{icache,page_size,ssr}.c` | C runtime | `exec_memory_wx_lifecycle_spec.spl`, `ssr_scalar_runtime_adapter_contract_spec.spl` |
| Singletons (12 more) | ~43 | e.g. `src/app/{depgraph/main,test_runner_new/trace_worker_lane_main,tools/tee.spl,tools/tee/main.spl,cli/bootstrap_main.spl,llm_caret/claude_full/components/agents/new-agent-creation/wizard-steps/GenerateStep.spl}`, `src/compiler/{35.semantics/const_fold.spl,common/hal/rt_hal_{contract,static_binding}.spl,tools/verify/mcdc_hal_migration.spl,99.loader/{aspect_acquisition.spl,loader/arch_validator.spl}}`, `src/lib/{common/audio_effects.spl,common/error/error.spl,common/mcdc/scenario_exclusion.spl,common/structural/{environment_instruction,hal_provider}.spl,common/ui/host_winit_surface.spl,gc_async_mut/{cuda.spl,http_server/ssr_scalar_{owner_loop,runtime_adapter}.spl},nogc_sync_mut/{crypto/ssh_kex_runtime.spl,io/{hal_clock_dispatch,hal_device_dispatch}.spl,platform.spl}}`, `src/os/{apps/servers_user/web_tls_h2_v1.spl,apps/web_user/main.spl,compositor/hosted_backend_freebsd.spl}` | per-file owners | Includes retired/renamed products (`bootstrap_main.spl` retired per its own spec's name) and moved files (`src/lib/common/error/error.spl`, `src/lib/gc_async_mut/cuda.spl`). |

### C2. Missing `scripts/` (12 pairs)

`scripts/bootstrap/p3-entry-groups.shs` (×3 specs — bootstrap stage3 planner),
`scripts/mlk_s02_100t_generated_linux{,_boot}.shs` + `scripts/vivado_mlk_s02_100t_generated_linux.tcl`
(×7 — FPGA/Vivado generation lane, matches row cluster mlk_s02_100t),
`scripts/check/check-binary-closure-acceptance-v2.shs`,
`scripts/check/check-x25519mlkem768-scalar-perf.shs`.
Owners: bootstrap lane; hardware/FPGA lane; check-script authors.

### C3. Missing `doc/` (15 pairs)

- **Intentional absence controls (safe):** `doc/08_tracking/os/__no_such_ledger__.sdn`
  (duplicate_owner_spec negative control).
- **Missing perf baselines (8, from `perf_checklists_spec.spl`):**
  `doc/09_report/perf/{compiler,db,os}_baseline_2026.md`,
  `doc/10_metrics/perf/interp_baseline.md`,
  `doc/08_tracking/api_surface/web_quarantine.md`,
  `doc/08_tracking/bug/wal_replay_blank_row_2026.md`,
  `doc/10_metrics/runtime/sosix_unification_perf_report_2026-09-05.md`,
  `doc/07_guide/hardware/mlk_s02_100t_assumed_profile.md` — checklist cites
  reports never committed; owner: plan_acceptance/perf-baseline lane.
- **`doc/08_tracking/baselines` (2, from `engine2d_primitives_spec.spl` and
  `sys_gui_005_cleanup_lifecycle_spec.spl`)** — the directory itself does not
  exist at HEAD; likely a renamed baseline root (current baseline files live in
  `scripts/check/*_baseline.txt`). Owner: engine2d / sys_gui spec authors.
- `doc/00_llm_process/feature_expert/gpu_containers_unified` + `doc/04_architecture/lib/gpu_containers_unified` (2, rollout spec forward refs), `doc/08_tracking/trace/req_trace.md` (sspec modernization plan).

### C4. Missing `test/` fixtures (10 pairs)

- **Intentional controls (safe, 4):** `__cli_args_file_spec_missing_fixture__.spl`,
  `test/fixtures/compiler/frontend/absent_supplied_key_control.spl`,
  `test/unit/compiler/loader/not_real.spl`, plus the two `smux` references below.
- **Path-prefix bug (2, from `smux_caret_sspec_quality_system_spec.spl`):**
  cites `test/unit/os/smux_spec.spl` and `test/unit/os/smux/smux_dashboard_spec.spl`
  — the repo's unit tree is `test/01_unit/`, `test/unit/` has never existed;
  if these are `file_exists` positive legs they are silently vacuous. Owner:
  smux/caret spec author. *(Not an absence control — the spec name is a
  quality gate, not a negative fixture.)*
- **Forward references (4, from `sspec_modernization_plan_spec.spl`):**
  `test/03_system/app/gui/gui_web_notes_spec.spl`, `test/03_system/app/todo/todo_tui_spec.spl`,
  `test/03_system/os/baremetal/nvme_bit_table_spec.spl`,
  `test/05_perf/compiler_perf_statistics_spec.spl` — plan-spec TODO list.

## Verdict for row 1467

1. **Host-completable analysis: DONE (this doc).** Every one of the 388
   references is classified above into artifact (A), generated (B), genuine
   missing product (C1–C4), or intentional control.
2. **Named investigations answered:** MIR-destination cluster = 8 source-contract
   specs citing a `hir_destination_*` module set that does not exist at HEAD
   (compiler MIR lowering owner); PostgreSQL scalar-dispatch cluster = 6 specs
   citing a scalar-dispatch file layout inside the existing `postgres_mimic/`
   dirs that was never landed (database lane owner).
3. **Repair (point specs at real files, land missing products, or retire
   specs): owner work, NEEDS-RUNTIME** — all repair verification requires a
   runnable `.spl` runtime, unavailable on this host (seed cannot parse the
   current stdlib).
4. **Deployed-tool halves of the row** (launcher deployment, Rust/RISC-V
   artifact producers, subprocess cases on deployed tools,
   native_build_cache_plumbing): NEEDS-RUNTIME / off-host, unchanged by this
   classification.
5. **Watch item:** the reference count grew 326 → 388 in 4 days; without a
   drain lane or an allowlist split (A/B artifacts vs C products) the audit
   trend is adverse.

## Evidence commands (all read-only / checker invocations, run at `fac1cdbbf3a`)

```sh
# full scan (selftest is fatal-first, built in)
sh scripts/check/check-spec-missing-path-vacuity.shs
# -> FAIL -- 26562 specs checked, 388 missing-path references (exit 1)

# per-category split of the hit pairs (spec<TAB>path lines on stdout)
sh scripts/check/check-spec-missing-path-vacuity.shs | tail -n +3 | awk -F'\t' '
  NF>=2 { p=$2;
    if (p ~ /^(bin\/|src\/compiler_rust\/target\/)/) a++;
    else if (p ~ /^(examples\/09_embedded|tools\/)/) b++;
    else if (p ~ /^src\//) c1++;
    else if (p ~ /^scripts\//) c2++;
    else if (p ~ /^doc\//) c3++;
    else if (p ~ /^test\//) c4++; }
  END { print "A="a, "B="b, "C1="c1, "C2="c2, "C3="c3, "C4="c4 }'
# -> A=228 B=40 C1=82 C2=13 C3=15 C4=10   (C2 counts the p3/mlk rows incl. duplicates)

# cluster provenance
find src/compiler -name 'hir_destination*'        # -> no results at HEAD
ls src/lib/nogc_sync_mut/database/postgres_mimic/ # -> connection/wire/scalar_config only
ls src/lib/nogc_async_mut/database/postgres_mimic/ # -> parallel_linux_server/scalar_control only
find src/lib -maxdepth 3 -name future.spl         # -> no results in any of the 4 runtimes
ls -d doc/08_tracking/baselines                   # -> missing
```
