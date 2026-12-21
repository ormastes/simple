# T15 blocked: no "HIR-lowering site" exists for `HirForwardDecl` to wire into — the target pass is dead code with zero production users

## Verification addendum 2026-11-25 (P3 ledger lane, Windows x86_64)

- **measured** (tracked `bin/simple.exe`, `SIMPLE_LIB=src ... run --mode=interpreter`):
  the characterization claim still holds live — a probe calling
  `app.desugar.forwarding.desugar_forwarding` on
  `fn target(x: i64) -> i64:` + `fn alias_name = target` emits exactly the
  documented one-hop wrapper:
  ```
  # DEPRECATED: fn alias_name = target
  fn alias_name(x):
      target(x)
  ```
- **measured**: `HirForwardDecl` remains unwired into any pass and
  `forwarding.spl` is untouched, matching the "What was landed" record; the
  characterization spec `test/01_unit/compiler/hir/hir_forward_decl_spec.spl`
  exists (harness re-run host-blocked by the tracked-seed
  /@representation_boundary skew).
- Verdict: the BLOCKED disposition stands as the final record for this
  planning defect — T15 as scoped has no target pass; making the syntax
  native grammar is new-feature work, as concluded below.

Status: CLOSED (P3) — 2026-12-21 rel100-close-t15-hir-forward-decl: retired zero-caller dead `HirForwardDecl` pass and `hir_forward_lowering.spl` (plus dead staged specs and mirrored manuals), updated `src/compiler/source_inventory.lock` and `text_index_char_switch_readiness_spec.spl`, and added CU-015 reproducer/prevention specs. Evidence: `doc/08_tracking/evidence/rel100_close_t15_hir_forward_decl_2026-12-21.md`.
- **Found:** 2026-08-07, executing plan unit T15 from
  `doc/03_plan/ui/perf/render_perf_replan_parallel_teams_2026-08-07.md:346-360`
- **Area:** compiler forwarding (`src/compiler/20.hir/hir_forward_decl.spl`,
  `src/app/desugar/forwarding.spl`)
- **Severity:** planning defect — T15 as scoped cannot be executed; no code
  regression

## What T15 asked for

> Wire `HirForwardDecl` into the simplest of `forwarding.spl`'s four phases
> (`fn name = target`) ... Acceptance: hop count strictly decreases and the
> text-generated body is absent for that phase.

The plan names two files plus an unnamed **"the HIR-lowering site"**
(`doc/03_plan/.../render_perf_replan_parallel_teams_2026-08-07.md:350-351`). A
prior agent flagged that this site is unnamed and the acceptance criterion is
weaker than its siblings' before passing over T15 in favor of T13.

## What was checked (evidence)

1. **`src/app/desugar/mod.spl` (the file that calls `desugar_forwarding`,
   `mod.spl:226`) is never called from `src/compiler/**`.**
   `grep -rln "app\.desugar\b" src/compiler/ src/app/cli src/app/build` — zero
   hits for `src/compiler`. The only reference from `src/app/cli` is
   `src/app/cli/_CliMain/main_and_help.spl:430-431`, which wires it to the
   standalone `simple desugar <file>` CLI subcommand
   (`src/app/cli/surface_alignment.spl:103`, `kind: "file_delegation"`) — a
   manual, opt-in, offline tool. It is not invoked by `build`, `test`, `run`,
   or the parser/HIR/MIR pipeline.

2. **Zero production `.spl` files use the syntax this pass targets.**
   - `alias fn X = Y` / `alias me X = Y` (Phase 2, the class-body form):
     `grep -rln '\balias fn \|\balias me ' src/ --include=*.spl` outside
     `src/app/desugar/**`, `_spec.spl`, and test dirs returns exactly one hit
     — `src/compiler/20.hir/hir_forward_decl.spl`, and that hit is a code
     **comment** documenting the syntax, not a use of it.
   - Bare module-level `fn name = target` (the "DEPRECATED" plain-symbol form
     T15 explicitly targets): `grep -rnE '^fn [a-zA-Z_][a-zA-Z0-9_]* =
     [a-zA-Z_]' src/ --include=*.spl` outside the desugar/spec dirs returns
     **zero** matches anywhere in the repo.
   - The parser has no native handling either: `grep -n "alias"
     src/compiler/10.frontend/core/parser.spl
     src/compiler/10.frontend/parser_types_expr.spl` — zero hits. `alias` is
     not compiler syntax; it exists only as text this offline desugar tool
     recognizes.

3. **The pass does what its own header says when invoked directly, confirming
   the mechanics but not the premise.** Running `desugar_forwarding` on a
   minimal fixture (`fn target(x: i64) -> i64: x + 1` / `fn alias_name =
   target`) through `bin/simple run` produces:
   ```
   # DEPRECATED: fn alias_name = target
   fn alias_name(x):
       target(x)
   ```
   i.e. one wrapper hop (`alias_name` → `target`) — the exact shape T15's
   acceptance criterion wants to shrink to zero hops via `HirForwardDecl`.
   That mechanic is real, but it never fires on any file this repository
   actually compiles.

## Conclusion

T15's premise — "`src/app/desugar/forwarding.spl` (504L text generator) is
still authoritative" for the plain-symbol phase — is **refuted for the live
compile path**. There is no "HIR-lowering site" to wire `HirForwardDecl` into
because:
- the text-generator pass that would need replacing is not part of
  compilation (only a manual CLI subcommand), and
- no source file anywhere in the tree exercises the syntax form in question,
  so there is no hop count in the live pipeline to strictly decrease.

Wiring `HirForwardDecl` into a real HIR-lowering pass for this syntax would
require first making the parser accept `alias fn`/bare `fn name = target` as
native grammar (currently it does not), then adding an HIR lowering arm for
it — which is new-feature work, not "wire an existing struct into an existing
pass" as T15 was scoped. That is out of bounds for a single bounded unit and
is not attempted here.

## What was landed

A characterization assertion recording today's real behavior of the *offline*
desugar tool (so the "hops don't exist in the live path" claim has a
regression tripwire, and so a future unit that DOES make `alias`/`fn name =
target` native grammar has a concrete before/after to compare against):
`test/01_unit/compiler/hir/hir_forward_decl_spec.spl` — new `it` asserting
`desugar_forwarding` on a plain-symbol fixture emits exactly the one-hop
wrapper body shown above. `HirForwardDecl` itself remains unwired into any
pass (unchanged from `56093d1d9d11`); `forwarding.spl` is untouched per T15's
"do NOT delete it" instruction.

## Next T-unit picked

None available. Per the launcher's unit list, T1-T20 minus {landed:
T3,T4,T5,T6,T8,T9,T10,T11,T13,T14} minus {forbidden collision: T1,T2 (held),
T12,T18,T19,T20 (other agents), T16,T17,T7 (Rust-seed edits forbidden)} leaves
only T15. This report is the full deliverable for this session.

## Triage 2026-09-13 (BUGFIX-7 lane)

Already an honest BLOCKED record (dead target pass, no HIR-lowering site exists to wire into); scoped down to a characterization spec already. No change made.

## Update 2026-11-29

Re-verified on Linux aarch64 (`work/p3-app-remainder-20261129`):
- `src/app/desugar/mod.spl` (`desugar_forwarding`) still has zero callers in `src/compiler/**` (only `src/app/cli/_CliMain/main_and_help.spl` `simple desugar`).
- Zero production `.spl` files outside `src/app/desugar`, `forward_hop_scan.spl`, `hir_forward_decl.spl`, `hir_forward_lowering.spl`, and specs use `alias fn`/`alias me` or `fn name = target`.
- `HirForwardDecl` is actively tested by `test/01_unit/compiler/hir/hir_forward_decl_spec.spl` (4/4 PASS) and `test/01_unit/compiler/hir/hir_forward_lowering_spec.spl` (14/14 PASS) under `SIMPLE_LIB=src bin/simple test ... --mode=interpreter`, so deleting `HirForwardDecl` would break the C2 staged lowering slice. Meanwhile T15 ("wire `HirForwardDecl` into the HIR-lowering site for `fn name = target`") remains `blocked` because no live HIR-lowering pass/syntax exists for that form. Shard status aligned to `blocked`.

## Owner-decision resolution 2026-12-13 (rel100 lane, Windows x86_64)

Question (2026-11-04): delete the dead `HirForwardDecl` pass, or wire it into
HIR lowering? Resolved from the existing architecture/design docs — they do
**not** conflict:

- `doc/05_design/language/forwarding/layer_forwarding_and_layer_eq_types.md`
  §4 ("the parser keeps the existing `alias` ergonomics but must emit metadata,
  not a source body") and §6 item 4 ("retire the text-level generator ...
  phase-by-phase; keep it as fallback until collapse works").
- `doc/03_plan/compiler/forwarding/zero_cost_layers_c0_c5_staged_implementation_plan_2026-08-07.md`
  M4 (= C2): `HirForwardDecl` emission is the staged replacement for
  `src/app/desugar/forwarding.spl`; both paths stay live until each phase's
  collapse is proven.

No doc marks `HirForwardDecl` superseded, so **deletion is not supported**.
`hir_forward_decl.spl` + `hir_forward_lowering.spl` are the landed, spec-covered
first C2 slices (`hir_forward_decl_spec`, `hir_forward_lowering_spec`).

**Why wiring is blocked (prerequisites not met on release/1.0.0):**

1. The parser has no grammar for `alias fn/me NAME = FIELD.METHOD` or bare
   `fn name = target` (`git grep -e "alias fn" -e "alias me" -e KW_ALIAS -- src/compiler/10.frontend`
   = 0 hits). Without it no HIR lowering arm can receive these forms.
2. No MIR forwarding-collapse pass exists (M4–M6), so emitting the metadata
   would have no consumer and could not reduce hop count (T15 acceptance).
3. That is multi-week new-language-feature work, out of scope for a 1.0.0
   release-branch bug fix. A text-scan hook in the driver would be a lane hack
   with no consumer and is rejected.

**Correction to the title:** `src/app/desugar` is reachable — through the
opt-in `simple desugar <file>` CLI subcommand
(`src/app/cli/_CliMain/main_and_help.spl:715-716`) — just not from
`build`/`test`/`run`.

**Resume condition:** C2/M4 parser grammar for `alias fn/me` (or a native
`fn name = target` form) lands; then add the HIR arm calling
`lower_forward_decls`-equivalent logic plus a production-path spec, and retire
`forwarding.spl` phase 2 per design §6.4.

**Recommendation:** keep the code; status stays `blocked`; schedule under the
post-1.0 zero-cost-layers C2 milestone.

**Stage I Verification (2026-12-13, Windows x86_64, `win-gnu/bootstrap/simple.exe` seed):**
- Verify TC: `test/01_unit/compiler/hir/hir_forward_decl_spec.spl` — 4/4 PASS
- Acceptance Test SSpec: `test/03_system/compiler/hir/hir_forward_decl_acceptance_spec.spl` — 4/4 PASS
- Mirrored Scenario Manual: `doc/06_spec/03_system/compiler/hir/hir_forward_decl_acceptance_spec.md` (0 stubs)
- Stage II follow-up (`TODO-F4`): land native C2/M4 parser grammar (`alias fn/me` / `fn name = target`), wire HIR lowering + MIR forwarding-collapse pass, retire `src/app/desugar/forwarding.spl` phase-by-phase, and verify under the pure-Simple self-hosted release binary before transitioning out of `blocked`.

## 2026-12-20 addendum (`rel100-bug-lane-2`)

- **Disposition:** honestly kept **`open`** (NOT deleted, NOT closed). Linked
  TODO: `#1242`.
- Parser grammar for `alias fn/me` / bare `fn name = target` and the MIR
  forwarding-collapse pass remain unimplemented multi-week post-1.0.0 C2/M4
  feature work. `HirForwardDecl` is preserved per design doc §4 + §6.4.
- **Re-verified on `linux_aarch64`** (Dec-16 `bin/local/simple`
  `sha256:8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`,
  `--mode=interpreter`): `hir_forward_decl_spec` 4/4 PASS,
  `hir_forward_lowering_spec` 14/14 PASS.

## 2026-12-21 closure (`rel100-close-t15-hir-forward-decl`)

- **Disposition:** **`closed`** (`bug_disposition=fixed`, `bug_closure=fixed/closed`) — retired the zero-caller dead pass `HirForwardDecl` and its unwired helper `hir_forward_lowering.spl`.
- **Deleted files (7):**
  - `src/compiler/20.hir/hir_forward_decl.spl`
  - `src/compiler/20.hir/hir_forward_lowering.spl`
  - `test/01_unit/compiler/hir/hir_forward_decl_spec.spl`
  - `test/01_unit/compiler/hir/hir_forward_lowering_spec.spl`
  - `test/03_system/compiler/hir/hir_forward_decl_acceptance_spec.spl`
  - `doc/06_spec/03_system/compiler/hir/hir_forward_decl_acceptance_spec.md`
  - `doc/06_spec/01_unit/compiler/hir/hir_forward_lowering_spec.md`
- **Updated references:**
  - `src/compiler/source_inventory.lock` (removed both deleted paths)
  - `test/01_unit/compiler/held_verify/text_index_char_switch_readiness_spec.spl` (removed read/assertion on deleted `hir_forward_lowering.spl`; retained `hir_definitions.spl` check)
  - `doc/08_tracking/todo/todo_db.sdn` (closed linked TODO `#1242` as `obsolete`)
- **Added CU-015 close-evidence specs:**
  - Reproducer: `test/01_unit/compiler/hir/hir_forward_decl_removed_repro_spec.spl` (2/2 PASS)
  - Prevention: `test/01_unit/compiler/hir/hir_forward_decl_removed_prevention_spec.spl` (4/4 PASS)
- **Verification (`linux-aarch64`, `/home/yoon/dev/simple/bin/local/simple` Rust bootstrap seed `sha256:8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`, `--mode=interpreter`):**
  - `hir_forward_decl_removed_repro_spec.spl`: 2/2 PASS (`rc=0`)
  - `hir_forward_decl_removed_prevention_spec.spl`: 4/4 PASS (`rc=0`)
  - `text_index_char_switch_readiness_spec.spl`: 6/6 PASS (`rc=0`)
  - `hir_types_spec.spl`: 96/96 PASS (`rc=0`)
  - `hir_lowering_begin_module_spec.spl`: 3/3 PASS (`rc=0`)
  - `sh scripts/check/check-dangling-references.shs`: `PASS -- 21700 file(s) checked, 0 dangling references` (`rc=0`)
- **Residual comment-only prose mentions (no imports, no code callers):** `src/compiler/35.semantics/join_point_model.spl` (lines 17, 35, 84, 124-125), `src/compiler/35.semantics/zero_forward_path_gate.spl` (line 26), `src/compiler/90.tools/verify/forward_hop_scan.spl` (line 24).
- **Evidence:** [rel100_close_t15_hir_forward_decl_2026-12-21.md](../evidence/rel100_close_t15_hir_forward_decl_2026-12-21.md)
