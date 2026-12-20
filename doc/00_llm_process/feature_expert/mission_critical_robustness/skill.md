# Feature Expert: Mission-Critical Robustness (Simple vs Rust)

## Role

Own the process knowledge for the mission-critical robustness campaign: making Simple's
robust/mission-critical profile mechanically enforced and evidence-backed so its safety
claims meet or exceed Rust's for a declared certified subset.

## Pipeline Links

- [research](../../skill_command/skills/pipe/research/skill.md)
- [design](../../skill_command/skills/pipe/design/skill.md)
- [impl](../../skill_command/skills/pipe/impl/skill.md)
- [verify](../../skill_command/skills/pipe/verify/skill.md)
- [release](../../skill_command/skills/pipe/release/skill.md)

## Feature Links

- Research (plan + verified audit): `doc/01_research/language/simple_vs_rust_mission_critical_2026-07-27.md`
  — §13 = repo-verified ground truth (file:line) for every audit claim.
- Research (safety-property parity): `doc/01_research/language/simple_vs_rust_safety_property_audit_2026-07-28.md`
  — 15-row verification matrix, 4-category classification (spec'd-unimplemented /
  not-on-spec / conflicts / Rust-better-elsewhere), gap list G1-G10.
- Requirements: `doc/02_requirements/language/mission_critical_profile.md`
- Plan (waves + lanes): `doc/03_plan/agent_tasks/mission_critical_robustness_parallel_agents_2026-07-27.md`
  — Batch 1 (truth foundations) + Batch 2 (safety-property enforcement SF1-SF6).
- SPipe state: `.spipe/mission_critical_harden/state.md` — live lane ledger, AC-1..AC-7.

## Key decisions (user-made)

- **Profile ladder rename (2026-07-28):** moderate (unchanged), strict (formerly lib), robust (formerly reliable), critical (formerly mission-critical). Old names are deprecated aliases (warn once). See `doc/02_requirements/language/mission_critical_profile.md` § Profile ladder rename.
- **Engine axis + default pairing (2026-07-28):** interpreter is the DEFAULT engine for run/test (dev loop); compiler/loader (native build) defaults to robust at WARN severity during migration. Interpreter/JIT→moderate; compiler/loader→robust-at-warn; `--profile` CLI flag or `simple.sdn [lints] profile=` override per-package. Bare `bin/simple run` = interpreter+moderate.
- Const-by-default references in MC mode: WARN now (`W-MC-REF-001`, landed), deny at
  critical profile v2. `mut` params + `me` receivers are the mutation opt-ins.
- No unwrapped foreign resource (REQ-MC-023): WARN now (`W-MC-RES-001`, landed but
  DORMANT pending lint redeploy — WP-3.5), deny at critical profile v2. See
  `doc/02_requirements/language/mission_critical_profile.md` § REQ-MC-023 and
  `src/compiler/35.semantics/lint/unwrapped_foreign_resource.spl`.
- Short borrowing range is a DESIGN DECISION, not a gap — never "fix" toward Rust.
- Unsafe: keep `unsafe:` blocks; replace blanket-allow with capability-scoped
  `@unsafe(reason, capabilities:[...])` + manifest in critical profile.
- Class-param mutation-by-design (s19 fix) is NOT reverted; enforcement layers on top.
- **PE profile-aware execution (REQ-MC-012):** `run`/`test` accept `--profile=moderate|strict|robust|critical` flag; profile gates lint levels + runtime check strictness. Deferred to Batch 3.
- **PR2 profile-rename-and-defaults lane:** implement deprecated aliases; compiler/loader robust-at-warn phasing. Queues behind R2; same config file.

## Affected layers / layer experts

- 35.semantics (lint: primitive table, semantic_api checker, const_ref, safety_checker)
- 50.mir + 55.borrow (SF1 borrow-feed) — see [mir_lowering](../../layer_expert/mir_lowering/skill.md)
  and [borrow_check](../../layer_expert/borrow_check/skill.md)
- 95.interp (SF3 OOB trap)
- 70.backend (CUDA layout, Lean backend) — see [backend](../../layer_expert/backend/skill.md)
- stdlib concurrent/ + engine/resource/ (SF4 guards, SF5 generation handles)

## Implementation constraints

- Agents work disjoint file ownership; orchestrator commits; no agent self-declares done.
- Reproduce-first red specs for defect fixes; A/B both engines (neither individually
  trustworthy — see memory `reference_neither_engine_trustworthy_2026-07-27`).
- Native Dict.get() struct-payload corrupt + Dict.len()=-1: contains_key + index reads.
- Test runner contends under parallel sessions: foreground timeout 590s, direct-driver
  (`bin/simple run`) fallback, record blocked-on-runner explicitly.

## Verification commands

```bash
bin/simple test test/01_unit/compiler/lint/primitive_types_parity_spec.spl
bin/simple test test/01_unit/compiler/lint/const_ref_default_spec.spl
bin/simple test test/01_unit/compiler/types/units_newunit_registry_spec.spl
bin/simple test test/01_unit/compiler/semantics/symbol_id_spec.spl
bin/simple test test/00_formal_verification/compiler/tool_checker_spec.spl
```

## Handoff notes (2026-07-28, end of push wave)

**Everything below is PUSHED to origin/main and content-verified on the remote**
(6+ fast-forward pushes; commits e0bbe7daa10, 7938ce048b7, f07011139db1,
b51dd1c99ce6 among them). Full lane-by-lane evidence:
`.spipe/mission_critical_harden/state.md` ledger.

Landed: Batch 1 (P/N/G/S/B1/R/R2/A1); Batch 2 highlights — SF2 found the
campaign's two headline defects (`SafetyChecker` was a `struct` so every
recursive diagnostic was silently discarded — the pass NEVER reported anything;
`unsafe:` blocks never parsed due to a dead legacy lexer slot); SF4 redone on
generics after `fn(Any) -> Any` closure params proved to return nil (guard was
destroying mutex data every call); SF1 landed dataflow but its GOAL is blocked
on a design decision (below). Debug spine: DS1 span truth, DS2 DiagnosticV1,
DS3 DWARF wiring (real llvm-dwarfdump gate), DS5 MIR instruction spans, HS1
`HirFunction.span` population (the one hole DS1/DS3/DS5/DS2 all dead-ended at),
DS4 log text-dispatch. PR2 profile ladder rename (strict/robust/critical +
warn-once aliases) + docs. SE1: safety pass now ENFORCES at profile-gated
severity (`SIMPLE_SAFETY_PROFILE`: robust→ctx.add_warning, critical→
ctx.add_error; default advisory unchanged).

**Open — needs USER decision (do not implement without it):**
1. Move semantics: `emit_move` has zero callers BY DESIGN — Simple has no
   surface move sites (struct assign=copy, class=share, `iso` erased to Infer).
   Options + recommendation (make `iso` real) in
   `doc/01_research/language/simple_vs_rust_safety_property_audit_2026-07-28.md`
   § C3-NEW.
2. Another session's `feat(ui)` conflict root (5ff78c368048) — local only,
   never resolve it from this campaign's sessions.

**Batch D COMPLETE (2026-07-29):** DS1-DS8 all pushed. SE1+SE2 landed — the
safety pass ENFORCES and all three rules fire (SE2b found the third
silent-pattern-acceptance dead-code defect: `check_stmt` matched nonexistent
variants `Val`/`Var`/`AssignOp`, so every val/var initializer went unwalked).
DS6: real subprocess-pipe GDB MI transport + token table + lossless
breakpoints (seed lacks `rt_process_spawn_piped` — system spec skips honestly,
filed). DS7: CrashBundleV1 honest subset (signal-context extern gap filed with
exact rt_* signatures, not stubbed). DS8: OTLP JSON exporter + ObserveContext
(task/actor ids as plain i64 — real types live a tier up; wiring into std.log
+ scheduler is the named follow-up). Also RT1: a concurrent session's
monitor-timeout WIP broke EVERY `simple test` (`to_int("")` + interpreter
evaluates both sides of `and`) — fixed forward at all 4 sites.

**Next:** Batch 3 (G2 E1047, G7 iterators, G8 Transfer/Share, G9 cancellation,
Miri-mode, editions, SBOM); ObserveContext wiring; signal-capture externs
(runtime work); PE engine-flag lane.

**New landmines filed today (read before touching these areas):**
- `interp_lint_main_then_frontend_dict_to_int_2026-07-28.md` — executing
  lint-main's graph then `parse_full_frontend` in ONE interpreter session
  fails "cannot convert dict to int"; import alone is harmless. Never import
  `compiler.tools.lint.main` from driver-layer code or frontend-driving specs.
- `any_typed_closure_param_destroys_value_2026-07-28.md` — `fn(Any)->Any`
  params return nil; use generics `<T>`.
- `string_interpolation_silently_evaluates_literal_braces_2026-07-28.md` —
  `"{!0}"` renders `!true`; escape `{{ }}` or build braces via char codes.
- `hir_symbol_table_only_records_first_function_2026-07-28.md` — tooling-only
  (runtime fine); breaks md-links/LSP lanes until fixed.
- Stale-WC hazard is ACUTE: five separate disk files were behind origin in one
  day (mir_lowering_stmts, declaration_lowering, driver.spl −223 lines,
  driver_types, log.spl reverted twice). ALWAYS diff against fresh origin and
  run the me/fn symbol-loss guard before committing; commit via temp
  `GIT_INDEX_FILE` reland when `.git/index.lock` is contested.

---

## Aerospace / `space-a` hardening — verified state 2026-08-07

Plan: `doc/03_plan/language/assurance/aerospace_hardening_plan_2026-08-07.md`
Research: `doc/01_research/language/assurance/aerospace_grade_hardening_research_2026-08-07.md`

**Settled:** no fifth strictness profile. `critical` stays canonical; compose
strictness × runtime family × `aero-a`/`space-a` assurance grade × mission
deployment SDN. `flight-core-v1` is a coding convention set, not a tier.

**Four things a future agent will otherwise re-derive the hard way:**

1. **Project-level profile pinning is non-functional today.** `load_from_sdn`
   parses then returns defaults (`80.driver/project.spl:81-90`);
   `set_active_profile` (`:133`) has zero callers; all three TOML-ish
   `[lints] profile =` scanners (`_LintMain/config_and_model.spl:335-352`,
   `_CliCommands/handler_commands.spl:114-131`,
   `test_runner/test_runner_config.spl:48-71`) always return `""` because no
   `simple.sdn` in the repo has a `lints` key. There is no legacy form to
   migrate — delete the scanners, implement the documented `lints:`/`profile:`
   form. `SIMPLE_SAFETY_PROFILE` is a process-global env var, re-read per call
   by the driver but **latched once** by the interpreter (`eval_decls.spl:297`).

2. **`@noalloc` has a circular hole.** `35.semantics/gc_boundary_check.spl:96`
   hard-codes the noalloc family `allocates: false` and `:140` matches by
   **prefix**, so that family's own exported `mimalloc_alloc` / `SharedHeap`
   (`nogc_async_mut_noalloc/__init__.spl:152,:190`) classify as non-allocating.
   Fix this before building anything on allocation classes. Filed:
   `doc/08_tracking/bug/noalloc_family_manifest_prefix_match_exempts_its_own_allocators_2026-08-07.md`.

3. **Sabotage is NOT a valid oracle for lint.** `bin/simple lint` runs the
   deployed binary, which predates its source (contains `MEXH001`, not `MEXH006`
   at `lint_checks.spl:65`). A `println` inserted into a **proven-wired**
   function did not appear while its diagnostic still fired. Use a positive call
   graph (`main_and_help.spl:322` → `cli_lint_commands.spl:46` →
   `entry_and_fixes.spl:342` → `:401`; two flat dispatch lists, no name-keyed
   table) plus a live behavioural run. This does not contradict the
   "compiler .spl edits are live under `bin/simple test`" note — different path.

4. **The defect shape here is a live text reimplementation shadowing an unwired
   semantic checker**, not an absent checker. Confirmed three times:
   `required_comment` (semantic `35.semantics/lint/required_comment.spl:86`
   unwired, text twin `lint_checks.spl:501,:545` live with a weaker `<10`-chars
   predicate), `stub_impl` (AST-STUB003 filtered at `entry_and_fixes.spl:124-126`,
   text STUB003 live at `lint_checks.spl:495-499`), and match exhaustiveness
   (MEXH001-006 registered at `lint_checks.spl:53-66`, nothing emits them).
   **Wiring the semantic checker without deleting its twin doubles the
   diagnostics.** Every wiring task must name the twin that dies.

**Reachability:** `bin/simple` is the Rust seed and stage-3 self-host is blocked,
so `src/compiler/**` work outside `90.tools/lint` lands dormant. The plan carries
a per-WP Reach column (🟢 merge / 🟡 needs lint redeploy / 🔴 blocked) instead of
one global disclaimer, and WP-3.5 owns the redeploy that makes 🟡 observable.

**External standards citations (ECSS, NASA, JPL, JSF, CERT, SPARK, Ravenscar,
F´, capDL, CompCert, TACLeBench, ARCHIE) are recorded "as-cited, unverified"** —
network fetch is blocked in this environment. Re-verify against controlled
documents before any of them becomes certification evidence.

**WP-12a's own follow-up gap, closed 2026-08-08:** `run_noalloc_manifest_scan`
(`90.tools/verify/noalloc_manifest_scan.spl:205`) registered every scanned
function with `allocates: false` hardcoded, even though the scan already
computes each function's own direct-alloc `expr_tags`
("new"/"interpolation") and simply discarded them at registration. That left
`NoallocViolationKind.TransitiveCall` (`noalloc_checker.spl:449`)
unreachable through the driver — only `FamilyImport` (family-prefix) could
fire. Fixed by deriving `allocates = entry.expr_tags.len() > 0` per entry.
Real-tree check first (19 `@noalloc` fns, 0 violations, unchanged before/after
— no false positives introduced), then sabotage-proven with a fixture. If a
future WP touches this driver again: `allocates` on a manifest entry now means
two different things depending on how it got set — `true` from a family-prefix
row (`RUNTIME_FAMILY_MANIFEST`) OR from this per-function direct-alloc
derivation — both correct, but conflating "which path fired" in a future
diagnostic message would be a regression in clarity, not correctness.

## Toolchain robustness: unstable test/build mode (2026-08-17)

The robustness claim extends to the toolchain that produces the evidence. A
build or test run that stops at the first dead unit, or that reports a
host-inflicted kill as a failure, cannot back a mission-critical claim.

Unstable mode = per-unit separate process for build and for test, run to the
END of the source list and the END of the test list, with classified outcomes
`OK/ERROR/CRASHED/TERMINATED/TIMEOUT/NOT_RUN`. `TERMINATED` (rc 143, SIGTERM)
and `TIMEOUT` are UNVERIFIED — never failures, never passes. Default ON for the
bootstrap path, OFF for interactive, explicit `--unstable`/`--no-unstable`
either way. The session daemon stays and is not the problem being solved.

- Contract + acceptance: `doc/02_requirements/infra/supervised_test_runner.md`
- Layer mechanics, the `run_all`-is-file-selection correction, and the earlyoom
  rc=143/144 evidence hazard:
  [test_runner layer](../../layer_expert/test_runner/skill.md)
- Build-side half of the same contract:
  [supervised_build feature expert](../supervised_build/skill.md)
- Lane record (authoritative, read-only for other lanes):
  `.spipe/unstable_test_mode/state.md`

### What actually landed (2026-08-17)

Test side, by lane, each verified by CONTENT rather than by commit success:

| lane | commit | what |
|---|---|---|
| A | `a3738dd8d0c` | `TestOptions.unstable_mode` / `unstable_mode_set`; `--unstable` / `--no-unstable` parsed |
| B | `882fb6e31ea` | `CRASHED:` / `TERMINATED:` / `TIMEOUT:` / `NOT EXECUTED:` prefixes + `INCONCLUSIVE` verdict |
| D | `e37cc015713` | bootstrap default via `SIMPLE_BOOTSTRAP == "1"`; mode line; `fail_fast=false` set explicitly when ON |
| F | `530fa623afa` | limit-exceeded early returns no longer hardcode `failed: 1` for timeout/memory/cpu |
| fork | `cafcc59ccef` | real signal numbers (139/134/137) classified; fork mode was falling through unclassified |
| single | `d03b800c7d6` | `test_runner_single.spl` routed through the shared classifier; **not at origin** as of the last check |

Ablation-proven (not merely asserted): with `530fa623afa~1` swapped into an
isolated worktree the `TIMEOUT:` prefix vanishes and the timeout returns to the
failed bucket; with the single-spec fix ablated a crash degrades from
`reason=child-died-by-signal` to `reason=zero-examples`.

### Corrections this campaign must not re-derive

- **`run_all` is FILE SELECTION, not keep-going.** `fail_fast` (default false)
  is the keep-going control. The original brief had this backwards.
- **An unbudgeted SIGKILL(137) is CRASHED, a failure.** Only SIGTERM(143) is
  TERMINATED/unverified, because earlyoom sends SIGTERM; a raw SIGKILL is
  indistinguishable from the compiler dying, so treating it as unverified would
  suppress real crashes. A budget-killed 137 is TIMEOUT via the `timed_out`
  flag, not via the signal.
- **Build-side per-unit process isolation is genuinely BLOCKED** — see the
  supervised_build entry. Run-to-end and classification already work in-process
  there; only crash CONTAINMENT is blocked. The code now PRINTS that unstable
  mode was requested but is not active on the build path rather than silently
  dropping the intent.

### Still open

- The `--unstable` help text and the `SPEC FILE VERDICT` line that still prints
  `failed=1` for a timed-out spec both live in the **Rust seed**
  (`driver/src/cli/help.rs`, `driver/src/cli/basic.rs:169`) and cannot be fixed
  by any `.spl` edit. Both close after the next seed redeploy:
  `bin/simple help test | grep unstable`, then re-run the five fixtures.
- Acceptance against the fixture set is being measured by another lane —
  **do not record a verdict here until that lane reports.**

## Any rules, opt-in lints (robustness item 7b, 2026-10-11)

- Three warn-first families, `allow` in EVERY profile (opt-in: `SIMPLE_ANY_RULES=warn` or a simple.sdn family level; never imply them from `robust`/`critical` — `src/compiler/simple.sdn` is `critical` and that made plain lint 2.5x slower),
  files under `src/compiler/**` only: `written_any_decl` (`W-ANY-DECL-001`),
  `any_fallback_use` (`W-HIR-INFER-003`), `any_receiver_use`
  (`W-ANY-USE-001/002`). Guide: `doc/07_guide/compiler/robustness/any-warn-rules.md`.
- `simple lint` does not lower HIR. With a family on it runs `<self> check
  <file>` with `SIMPLE_ANY_RULES=<mask>` and relays the findings;
  `SIMPLE_ANY_RULES=off` is the kill switch. Do not import HIR lowering into
  `90.tools/lint/_LintMain/*`: on the seed it costs +7 s per lint run (a
  top-level `use lazy` defers on the seed interpreter lane since 2026-11-29 --
  `doc/08_tracking/bug/seed_use_lazy_loads_eagerly_2026-11-29.md` -- but is
  loaded eagerly on the JIT lane whenever its importer names a name it
  binds), and a function-local `use`
  loses `impl` methods (`method index_module_callable not found on SymbolTable`).
- HIR cannot tell a written `Any` from the fallback one (both
  `HirTypeKind.Any`; unresolved imported type names are `Error`, not `Any`),
  so the declaration rule is a source scan (`written_any_scan.spl`).
- Shrink-only ratchet: `scripts/check/check-any-warn-rules-ratchet.shs`.

## Robust Boundaries / Library Units / Backend Hardening (release/1.0.0)

Landed (PR numbers): effects/semantics, lint, parser, build.

- Effect soundness: while-loop CONST bound needs counter progress (#10112,
  `src/compiler/35.semantics/effect_validation.spl`, spec
  `test/01_unit/compiler/semantics/effect_loop_bound_soundness_spec.spl`);
  effect admission / unknown handling (#10118, `30.types/type_infer/inference_effects.spl`,
  `effect_admission_spec.spl`); region admission + must_use wired into typecheck
  (#10132, `80.driver/hir_typecheck_consumer_v1.spl`).
- `must_use` discard check on typed HIR (#10120,
  `35.semantics/must_use_discard.spl`, `must_use_discard_spec.spl`).
- Lint cost tiers: fast/deep registry (#10121, `90.tools/lint/_LintMain/rule_cost_tier.spl`)
  and `simple lint --fast` Low-tier profile with completeness status (#10137).
  `SPL-BOUND-003` as-cast form + cross-function summaries (#10168,
  `35.semantics/lint/bound_unit_reassert.spl`).
- Arrow functional update `x->m()` (#10127, #10133 single evaluation and
  `?`-before-store; `10.frontend/core/parser_expr.spl`,
  `test/01_unit/compiler/frontend/arrow_functional_update_spec.spl`).
- Source ownership / provider policy rows: `SRC-001`, `PROVIDER-ABI-001`,
  `simple build doctor --source-ownership` (#10134,
  `src/app/build/doctor_cli.spl`, `build_doctor_source_ownership_spec.spl`).
- Library units: manifest closure, `units` CLI, `SPL-BUILD-ROLE-001`,
  extended-CI gates (#10179, `src/app/build/units_cli.spl`,
  `80.driver/driver_build/library_unit_{manifest,drift}_v1.spl`).
- Backend hardening: provider gate, receipt identity, backend contracts as
  data (#10181, `src/app/build/targets/{provider_gate,provider_receipt,backend_contracts}.spl`,
  `test/01_unit/app/build/backend_contracts_spec.spl`).
- Seed: per-module unit-suffix scope save/restore (#10135,
  `src/compiler_rust/compiler/src/units/scope.rs`).

Also merged: #10346 (f3677e0) boundary origin facts + `simple
robust` inventory; #10358 (1e6198c) where-only native unit ranges, `@must_use` attr +
imports, closure unit scope; #10351 (1e7e5b3) `provider_entry` emits `.provider.sdn` +
runtime SVE/RVV VL query. **#10351 merged but review FAIL: the provider gate
self-attests (it trusts the entry it generated); a fix PR is in progress.** Do
not treat the provider gate as independent evidence until that lands.

2026-12-05 rb-summaries: `hir_origin_table` now resolves multi-hop wrapper returns
(`fn_ret`, single-file, cycle-safe, ffi adapter breaks the chain); `call` rows keep
surface `origin: call` but `root_origin: extern_return`. Cross-module fn_ret via SIF
and nested-return/cast wrappers remain (todo 902-904).

2026-12-07 rb-originfield (todo 951): `origin_import_graph.spl` summaries now carry
aggregate origin: a constructor (local class/struct, or capitalised imported name)
with a foreign arg, or a `x.f = foreign` assignment, makes `x.f` reads foreign
(nested fields and wrapper-of-wrapper included). `MethodCall` joins `calls`; its
receiver is param 0 of the callee summary (`self`), so boundary flows through
methods use args index + 1. Callees still match by bare name (todo 1004).
