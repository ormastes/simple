# Simple ecosystem presentation and per-project preparation plan

2026-12-11 · base `release/1.0.0` @ `2a71dcb4d98d` (L0 review; the 2026-12-11 draft
stamped `8c8f2c125c9d`, the 2026-12-10 draft `82704ad`) · supersedes both drafts.

## Scope decision

**In scope:** present the ecosystem professionally, make `simple spm create/init`
produce agent-ready projects, and **prepare** every extraction candidate so it
*could* become its own repo.
**Out of scope (this round):** actually extracting any repo, replacing an in-tree
directory with a gitlink/pointer, changing any `040000`/`160000` tree mode, editing
`.gitmodules`, or changing source ownership. Those wait until the hosted-SDK
acceptance gate (D2) passes. Every "prepare" deliverable must be reversible and
leave the parent build unchanged.

## L0 review corrections (2026-12-11, verified against `2a71dcb4d98d`)

The earlier drafts stated several facts that the tree contradicts. Each lane brief
below is written against the corrected fact; do not re-derive from the drafts.

| Draft claim | Verified fact | Evidence |
|---|---|---|
| "SPipe, CUDA example, registry: existing gitlinks" (implied `.gitmodules` is authoritative) | Exactly **3** gitlinks exist: `.spipe/spipe`, `examples/08_gpu/simple_cuda_example`, `registry`. `.gitmodules` declares **13** entries; **11** of them are plain `040000` trees (payment, restaurant_webapp, simple_os, fpga_riscv, trace32_tools, korean_stock_mcp, llm_cli_tools, obsidian-search, svllm, simple_deeplearning_study) or absent (`examples/11_advanced/simple_db`). `registry` is a gitlink with **no** `.gitmodules` entry. Several entry names differ from their paths (`"examples/simple_cuda_example"` -> `examples/08_gpu/...`). | `git ls-tree -r HEAD \| grep ^160000`; `.gitmodules` |
| "Neovim integration: external repo" | In-tree at `src/app/nvim_plugin/` (`after/ ftdetect/ ftplugin/ lua/ plugin/`). | `git ls-tree HEAD src/app/nvim_plugin` |
| "IDE satellite" | In-tree at `src/app/ide/`. | `git ls-tree HEAD src/app/ide` |
| ERP "82 vs 67 files, 36 differ, 16 embedded-only, 1 standalone-only" | Embedded tree is 82 files; it is **not** in `.gitmodules` and its GitHub remote is recorded as absent. The 67/36/16/1 standalone numbers have no in-repo source -> **unverified**. | `git ls-tree -r HEAD examples/12_business/simple_erp \| wc -l`; `doc/03_plan/agent_tasks/simple_erp.md:10` |
| "`simple spm create` / `new` / `init` repair ... adopt preview/apply/repair, `spm doctor`-style env report" | `init`, `create`, `new` exist (`src/app/spm/main.spl:72-74` -> `cmd_init_run` / `cmd_create_run` in `src/app/spm/cmd_init.spl`). **`adopt` and `doctor` do not exist** — they are new features, not repairs. A second, separate scaffolder exists: `simple init` (`src/app/init/main.spl`, writes `simple.sdn`). | `src/app/spm/main.spl`, `src/app/spm/cmd_init.spl`, `src/app/init/main.spl` |
| Generated spec "fails on mutation" | Current template is a tautology: `expect("{profile}".len() > 0).to_equal(true)` (`cmd_init.spl:41-42`). It cannot fail on any mutation of the lib. | `cmd_init.spl:41` |
| "land via `gh pr merge --merge` (admin only per vcs.md)" | Backwards: `--merge` is the normal path; `--admin --merge` is the owner-only force-land exception. | `.claude/rules/vcs.md` § Force-landing |
| "Simply catalog" (unqualified) | Simply is the **external** repo `github.com/ormastes/simply` (draft PR #9 referenced). L2 is cross-repo and outside this repo's gates. | `doc/03_plan/release/1.0.0/simple_completion_evidence_delta_2026-12-09.md:126` |
| "hosted SDK" as an L11/L12 precondition | `sdk/` holds only `kernel_plugin/`; M0 (installed SDK inventory) is recorded as blocked. L11/L12 cannot start until that changes. | `ls sdk`; `simple_completion_evidence_delta_2026-12-09.md:107` |
| `PROJECT.md` manifest (D3) | No `PROJECT.md` convention or template exists anywhere in `doc/` or `.claude/`. L6 defines the template once; L7–L10 fill it. | `git grep -l PROJECT.md HEAD -- doc .claude` (empty) |

## Deliverables

| ID | Deliverable | Exit evidence |
|---|---|---|
| D1 | Professional front door: root README (SDK quick start + one tested command + group index; the dated 2026-02-14 badge at `README.md:4` moved into a verification section), Simply catalog groups (Language & SDK, Dev Tools, Systems & Hardware, Applications, Libraries & Examples), Browser page owning Ego (service/headless mode) | Links checked, status matches evidence, no claim without receipt |
| D2 | `simple spm create` / `new` / `init`: meaningful lib/app templates (lib exports a real function + separate consumer fixture; generated spec fails on mutation), surface discarded write/mkdir results, **new** read-only `spm doctor` env report, **new** `spm adopt` preview/apply (idempotent: second apply = empty change list) | Black-box spec against installed CLI in a clean external dir: create -> test pass -> mutant fail -> restore pass; paths with spaces; POSIX + Windows launchers |
| D3 | Extraction **preparation** per candidate (below): `PROJECT.md` manifest (canonical identity, owner, license, import/ABI names, callers by path, build/test commands, baseline incl. known failures, intended integration mode), consumer fixture outside the subtree, `.gitmodules` vs `git ls-tree` reconciliation report | Parent build unchanged; standalone-style run of the subtree from an external dir recorded; no tree-mode or `.gitmodules` change |
| D4 | Gallery capture receipts (IDE, SimpleOS desktop, Browser chrome, Ego textual session) via SSpec/semantic UI adapter with full provenance (commit, SDK, platform, renderer, theme/icon rev, digest) | Real captures only; GUI vs terminal receipts kept distinct |
| D5 | LLM acceptance harness: fresh-agent trial (discover -> change -> test -> seeded failure repair), >=3 runs/model before any cross-model claim | Recorded model, revisions, commands, exit codes, test counts, invented APIs |

## Extraction candidates (prepare only)

| Candidate | Path | Tree mode today | Prep action |
|---|---|---|---|
| SPipe, CUDA example, registry | `.spipe/spipe`, `examples/08_gpu/simple_cuda_example`, `registry` | `160000` gitlink | Control group: verify pin/URL agree; `registry` has no `.gitmodules` row — report, do not add |
| Neovim plugin | `src/app/nvim_plugin` | `040000` in-tree | PROJECT.md + pointer README |
| Restaurant app | `examples/06_io/restaurant_webapp` | `040000` in-tree (listed in `.gitmodules`) | App pilot: PROJECT.md, path-reference census, run one task from external dir |
| Payment library | `src/lib/nogc_async_mut/payment` | `040000` in-tree (listed in `.gitmodules`) | Lib pilot: PROJECT.md, external consumer import, baseline failing specs |
| ERP | `examples/12_business/simple_erp` | `040000` in-tree (NOT in `.gitmodules`) | Reconciliation report only; standalone numbers must be sourced or dropped |
| Browser + Ego, IDE | `src/app/browser`, `src/app/ide` | `040000` in-tree | Identify actual build sources; product pointer page; Ego stays on Browser page |
| Foundational lib families | `src/lib/**` | in-tree | Stay in-tree; record why (see Carbon replan) |

## Parallel agent plan (Fable guides, small models implement)

Per memory policy: Fable writes each lane brief and reviews each PR; Sonnet/Haiku
implement; Haiku runs gates/landing. One `work/<topic>` branch + own worktree per
lane, one PR per lane against `release/1.0.0`, land via `gh pr merge --merge`
(`--admin` only as the owner force-land exception in vcs.md). Split any lane
estimated > 1 h. **Carbon** work is replanned below and runs separately; all other
lanes run in parallel now.

| Lane | Model | Depends on | Output |
|---|---|---|---|
| L0 plan review + Carbon replan | Fable | — | This file |
| L1 root README + verification section | Sonnet | L0 | D1 (repo side) |
| L2 Simply catalog grouping + Browser/Ego page | Sonnet | L0 | D1 (Simply side, external repo) |
| L3 spm black-box failing spec (TDD first) | Sonnet | L0 | Red spec for D2 |
| L4 spm template + result-propagation fix | Sonnet | L3 | D2 create path green |
| L5 spm `doctor` + `adopt` (new verbs) | Sonnet | L3 | D2 adopt/doctor |
| L6 `.gitmodules` <-> `ls-tree` reconciliation + PROJECT.md template | Haiku | — | D3 report + template |
| L7 Restaurant app prep | Sonnet | L6 | D3 PROJECT.md + external run |
| L8 Payment lib prep | Sonnet | L6 | D3 PROJECT.md + consumer |
| L9 ERP reconciliation report | Sonnet | L6 | D3 report |
| L10 Neovim/Browser/IDE pointers | Haiku | L6 | D3 PROJECT.md + pointer READMEs |
| L11 capture receipts | Sonnet | L4 + hosted SDK (blocked) | D4 |
| L12 LLM acceptance harness | Sonnet | L4, L5 + hosted SDK (blocked) | D5 |
| R* PR review per lane | Fable | each lane | approve / request fixes |
| G* gate + land | Haiku | R* | merged PR, `git ls-remote` verified |

Wave 1 (now, parallel): L1, L2, L3, L6. Wave 2: L4, L5, L7–L10. Wave 3: L11, L12
(only after the hosted-SDK precondition is evidenced).

### Lane briefs (file-level, executable by Sonnet/Haiku)

Common to every lane: worktree on `work/<lane>-20261211` from `origin/release/1.0.0`;
no edits under `src/lib/**` except where named; no `.gitmodules` edit; no tree-mode
change; `MUST_CHECK_PUSH_BUDGET_S=3600` on Windows pushes; PR body ends with the
attribution line; report `gh pr view <n> --json mergeable,mergeStateStatus` before
merging.

**L1 — root README.** Edit `README.md` only. (a) Move the 2026-02-14 snapshot badge
(`README.md:4`) and the caveat sentence at `README.md:94` into a new `## Verification`
section placed after `## Quick Start` (`:85`); link the per-release receipts named at
`:94`. (b) In `## Quick Start` add exactly one command that is tested in-repo, with the
spec path that tests it (candidate: `bin/simple test test/01_unit/app/spm/manifest_edit_spec.spl`;
verify it passes before citing). (c) Add a `## Ecosystem` group index (five groups from
D1) linking only to paths that exist (`src/app/browser`, `src/app/ide`,
`src/app/nvim_plugin`, `examples/06_io/restaurant_webapp`, `src/lib/nogc_async_mut/payment`,
`examples/12_business/simple_erp`, `.spipe/spipe`, `registry`). (d) Run a link check
over README.md (relative paths must `git ls-tree` resolve). No new claims without a
receipt path. ~45 min.

**L2 — Simply catalog (external repo `ormastes/simply`).** Not gated by this repo.
Produce a PR in `simply` that groups the catalog into the five D1 groups and gives
Browser its own page that owns the Ego section (service/headless mode). Record the
`simply` PR URL and head sha in `doc/03_plan/infra/ecosystem_presentation/simply_catalog_receipt_2026-12-11.md`
(one file, <= 30 lines) in this repo. Do not describe any Simple feature as available
unless `README.md` (post-L1) says so. ~45 min.

**L3 — spm black-box red spec.** Create
`test/03_system/app/spm/feature/spm_create_lib_blackbox_acceptance_spec.spl` (siblings
exist in that dir). Scenario: in a fresh temp dir with a space in its name, run the
installed `bin/simple spm create <name> --profile lib --dir <tmp>`; assert exit 0 and
that `src/main.spl`, `test/main_spec.spl`, `package.sdn` exist; run `bin/simple test`
in the project and assert pass; mutate the exported lib function body (change the
returned literal) and assert the generated spec **fails**; restore and assert pass.
Today the mutation step cannot fail (`src/app/spm/cmd_init.spl:41-42` is a tautology),
so the spec is RED by design. Also add a second scenario that deletes write permission
on the target dir and asserts non-zero exit (RED today: results are discarded, see L4).
Tag `@tag:in-development` until L4 lands. ~1 h.

**L4 — spm template + result propagation.** Edit `src/app/spm/cmd_init.spl` only.
(a) `_scaffold_main_source` `"lib"` arm (~`:36`): export a real function with a
non-trivial body (e.g. `fn add(a: i64, b: i64) -> i64`) and keep `main`. (b)
`_scaffold_test_source` (`:41`): for `lib`, import the generated module and assert a
concrete value (`expect(add(2, 3)).to_equal(5)`); keep a non-tautological assertion for
the other profiles (call the generated `main` or check the printed line). (c) In
`_scaffold_project` (`:44-93`) the results `_mk_root`, `_mk_src`, `_mk_test`,
`_w_main`, `_w_spec` are discarded; check each and return non-zero with a message
`spm create: failed to write <path>`. (d) Make L3's spec GREEN and remove its
in-development tag in the same PR. Do not touch `src/app/init/main.spl` (separate
scaffolder, out of scope). ~1 h.

**L5 — `spm doctor` + `spm adopt` (new verbs).** Add `src/app/spm/cmd_doctor.spl`
(read-only: prints toolchain path, `bin/simple --version`, detected `package.sdn`
/ `simple.sdn`, lockfile presence, writable cwd; never writes) and
`src/app/spm/cmd_adopt.spl` (`adopt --preview` lists missing `package.sdn` /
`src/` / `test/` / spec entries as a change list; `adopt --apply` creates only those;
second `--apply` prints an empty change list and exits 0). Add two match rows next to
`src/app/spm/main.spl:72-74` and help text. Unit specs in `test/01_unit/app/spm/`
(`cmd_doctor_spec.spl`, `cmd_adopt_spec.spl`), using temp dirs. Split into two PRs
(doctor, adopt) if over 1 h each.

**L6 — reconciliation report + PROJECT.md template (Haiku).** Produce
`doc/03_plan/infra/ecosystem_presentation/gitmodules_vs_ls_tree_2026-12-11.md`: a table
with one row per `.gitmodules` entry (name, declared path, url, `git ls-tree HEAD <path>`
mode, exists?) plus one row per `160000` entry missing from `.gitmodules` (`registry`).
Expected shape: 13 declared, 2 real gitlinks, 10 plain trees, 1 absent, 1 undeclared
gitlink. Also write `doc/03_plan/infra/ecosystem_presentation/PROJECT_md_template.md`
with the D3 field list. Report only — do NOT edit `.gitmodules`. ~30 min.

**L7 — Restaurant app prep.** Write `examples/06_io/restaurant_webapp/PROJECT.md` from
the L6 template. Callers by path: `test/02_integration/app/restaurant_webapp_spec.spl`,
`test/03_system/app/enterprise/restaurant_vertical_spec.spl`. Path census: `grep -rn
'\.\./\|src/lib\|examples/' examples/06_io/restaurant_webapp --include=*.spl
--include=*.sdn` -> list every reference that escapes the subtree. Copy the subtree to a
temp dir outside the repo and run `bin/simple run <tmp>/main.spl --help` (or the
smallest task that runs); record the command, exit code and first error line in
PROJECT.md "baseline". No source edits. ~45 min.

**L8 — Payment lib prep.** Write `src/lib/nogc_async_mut/payment/PROJECT.md`. In-tree
importers (from `git grep -l 'nogc_async_mut.payment\|std.payment' HEAD -- src test`):
`src/app/devhub/messenger/schema_profile.spl` (code), `src/lib/source_inventory.lock`,
`src/lib/unit_manifests/enterprise/simple.sdn` (manifests). Write an external consumer
fixture `test/02_integration/lib/payment_external_consumer_spec.spl` that imports one
public payment function and asserts a value; run `bin/simple test src/lib/nogc_async_mut/payment/test`
and record pass/fail counts as the baseline (known failures listed by spec name). No
edits inside `payment/` other than adding PROJECT.md. ~45 min.

**L9 — ERP reconciliation report.** Write
`doc/03_plan/infra/ecosystem_presentation/erp_reconciliation_2026-12-11.md`. Embedded
side: `git ls-tree -r --name-only HEAD examples/12_business/simple_erp` (82 files).
Standalone side: locate the standalone repo named in `doc/03_plan/agent_tasks/simple_erp.md`;
if no remote or local clone is reachable, state that and **delete** the 67/36/16/1
figures from this plan's candidate table in the same PR. If reachable, diff file lists
and content and report counts with the exact commands. No owner choice. ~45 min.

**L10 — Neovim / Browser / IDE pointers (Haiku).** Write `PROJECT.md` (L6 template)
in `src/app/nvim_plugin/`, `src/app/browser/`, `src/app/ide/`. For browser and ide,
"build sources" = the `.spl` entry files under each dir plus any `targets.sdn` /
`config/build/*.sdn` row naming them (`grep -rn 'app/browser\|app/ide' targets.sdn
config/build`). Browser's PROJECT.md owns an "Ego (service/headless)" subsection
(`git grep -il ego HEAD -- src/app/browser` -> 4 files; list them). No source edits.
~45 min.

**L11 / L12 — blocked.** Precondition: an installed, hosted SDK outside the compiler
repo that runs `spm create`, build and SSpec. Today `sdk/` contains only
`kernel_plugin/` and M0 is recorded as blocked
(`doc/03_plan/release/1.0.0/simple_completion_evidence_delta_2026-12-09.md:107`). Do
not start; when the precondition is evidenced, L11 writes the SSpec capture adapter
receipts under `doc/09_report/` and L12 the harness under `test/03_system/app/spm/feature/`.

## Carbon packs replan (L0, 2026-12-11)

**What exists.** Two decompositions of `src/lib` are live in parallel and are not yet
reconciled:

1. **Carbon 16 packs** (`config/build/carbon_lib_packs.sdn`, schema
   `simple.carbon-lib-packs/v1`): partitioned by *directory category*
   (`common`, `nogc_*`, `gc_*`, `compiler_*`), each with semver + ABI major/minor and
   a dependency DAG; planner `src/compiler/80.driver/libver/pack_plan.spl`; naming
   `libver/naming.spl`; builder `scripts/build/build-carbon-libs.shs --check-versions`.
   `group carbon_libs: default: false` — opt-in, the umbrella
   `config/build/stdlib_static.sdn` is still what builds. The config's own header
   records that `src/lib` still has bidirectional SCC edges across these categories,
   so the packs cannot yet be built as independent archives.
2. **Semantic library units** (`src/lib/unit_manifests/*/simple.sdn`, 53 units;
   design `doc/05_design/lib/stdlib/semantic_library_units.md`, status "proposal",
   owner directive "lib should be semantically divided"): partitioned by *meaning*.
   Ratchets `scripts/check/check-lib-unit-graph.shs` and
   `check-compiler-app-unit-graph.shs` with baselines in `scripts/check/lib_unit_graph/`;
   back edges 174 -> 145 across the `lib-split stage 1 r2` series (one revert,
   `bc678a4912ad`, in that series).

**Recent Carbon activity** (`git log -- config/build/carbon_lib_packs.sdn`): the
last four commits (`70310cbd24de`, `d285bb505d39`, `4538e3f67d59`, `34621277dac7`) are
version bumps + M0 census refreshes (`doc/03_plan/release/1.0.0/prsb_m0_*_2026-12-11.*`)
with no structural change. `--check-versions` is referenced only by
`config/check/ci_attest_checks.sdn`; it is **not** a row in
`config/check/must_check_gates.sdn`, so the "pre-push gate" in
`lib_dylib_versioning_plan.md` § Carbon is not enforced on push.

**What remains, in order (prepare only; no extraction, no default flip):**

| # | Step | Owner | Exit evidence |
|---|---|---|---|
| C1 | Finish the back-edge ratchet to 0 for the units that map onto pack boundaries (`common`, `nogc_sync_mut`, `nogc_async_mut`); continue the `lib-split stage 1` series | Sonnet lanes, Fable review | `back_edge_baseline.txt` shrinks monotonically; no revert in series |
| C2 | Reconcile the two axes: write `doc/05_design/compiler/incremental_build/carbon_packs_vs_semantic_units.md` mapping each of the 53 units to exactly one of the 16 packs (or proposing a pack split); flag units that straddle | Fable | Every unit has one pack; straddlers listed with the edge that causes it |
| C3 | Promote `build-carbon-libs.shs --check-versions` to a `local`-tier row in `must_check_gates.sdn` (with dispatch case), so manual version bumps become verified rather than chore commits | Haiku | Row + exact dispatch arm; `--selftest` passes |
| C4 | Automate the bump: derive `VERSION_BUMP_REQUIRED` from `iface_digest` in `pack_plan.spl` and have `--check-versions` FAIL (not just report) when a pack's public interface changed without a bump | Sonnet | Fixture: interface edit without bump -> FAIL; body edit -> PASS |
| C5 | Only after C1–C4: trial `group carbon_libs` on one leaf pack (`simple_common`) in a bootstrap lane, measure RELINK_ONLY vs full relink; `default` stays `false` | Build lane | Timing receipt under `doc/10_metrics/` |

**Risks.** (a) Axis mismatch: packs by directory vs units by meaning will drift until
C2 lands; any extraction candidate in `src/lib/**` (payment) must cite its unit AND
pack. (b) Bumps without structure: the recent chore bumps add version noise but no
isolation while the SCC edges remain. (c) Opt-in rot: `default: false` code paths are
untested by the normal bootstrap; C5 is the first real exercise. (d) Payment
(`src/lib/nogc_async_mut/payment`) sits inside `simple_nogc_async_mut` and unit
`enterprise`; its extraction prep (L8) must not create a new back edge.

## Gates before any real extraction (next round)

1. Hosted SDK runs create, build and SSpec outside the compiler repo.
2. App and lib acceptance (D2 + D5) pass on that SDK.
3. Per-candidate PROJECT.md baseline reproduced from a fresh clone.
4. Rollback recipe (revert parent integration, restore pin/path/lock) demonstrated.
5. Carbon C1–C3 done for any `src/lib/**` candidate.
