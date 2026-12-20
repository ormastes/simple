# scripts/check vacuity census — guards that pass by construction or exit mute

**Date:** 2026-08-17
**Status:** OPEN — named fail-opens fixed and verified conforming (waves 1-5, re-verified 2026-11-11 lane ne4); backlog re-derived 2026-11-11: 59 of 201 directly-wired gates lack an em-dash verdict (wave-5 count 64 of 245 on the wider transitive universe)
**Lane:** scripts
**Related:** `doc/08_tracking/bug/engine_divergence_guard_hardcodes_stale_seed_2026-08-17.md`

## Summary

Census of all 637 `scripts/check/*.shs` against the two vacuity failure modes
named in `.claude/rules/vcs.md`: (a) pinning to a hardcoded, possibly stale
binary, and (b) exiting 0 having checked nothing / exiting non-zero without a
verdict line.

Measured, not inferred, unless marked.

## Census (measured by static scan, 2026-08-17)

| category | count (of 637) |
|---|---|
| A. references `bin/simple` with **no** `SIMPLE_BIN`/`SIMPLE_BINARY` override | 87 |
| B. contains **no** verdict token (`PASS —`/`FAIL —`/`ERROR —`) at all | 478 |
| C. has `PASS —`/`FAIL —` but **no** `ERROR — nothing was checked` path | 37 |
| D. has verdict lines but **no** `--selftest` | 103 |

Restricted to the 67 guards actually **wired** into the pre-push hook /
`land.shs` / `*.sdl` rule groups — i.e. load-bearing:

- **16 wired guards** are in category A (hardcoded `bin/simple`, no override).
  `bin/simple` here resolves to `bin/release/x86_64-unknown-linux-gnu/simple`,
  a Rust seed built **2026-08-16 22:59:37** — a guard pinned to it reports on
  the seed regardless of tree content.
  `check-engine-claiming-specs-use-probe`, `check-env-get-dead-fallback-guard`,
  `check-env-get-nil-abort-guard`, `check-lexer-radix-literal-suffix`,
  `check-lint-binary-staleness`, `check-lint-census`, `check-no-jit-module-drop`,
  `check-predicate-parser-native-build`, `check-render-perf-milestone-gate`,
  `check-simpleos-shell-hello-e2e`, `check-spec-lane`,
  `check-test-tree-divergence`, `check-trait-solver-method-resolution-variant`,
  `check-ui-showcase-layering`, `check-use-warning-oracle-deployed`,
  `check-utf8-slice-audit-live`.
- **12 wired guards** are in category B (no verdict line at all).

## Confirmed fail-open, by execution (exit code read into a variable, never through a pipe)

| guard | exit | last stdout line | defect |
|---|---|---|---|
| `check-cpu-backend-artifacts.shs` | **0** | `cpu_backend_matrix status=SKIP_UNAVAILABLE failures=0 skips=18` | passes having checked **0** of 18 items; no verdict line |
| `check-gpu-backend-layer-evidence.shs` | **0** | `gpu_backend_matrix status=SKIP_UNAVAILABLE backends=5 layers=20 ...` | same shape: every backend skipped, still exit 0 |
| `check-gui-web-2d-completion-criteria-placeholders.shs` | 0 | `gui_web_2d_completion_criteria_report=...` | exit 0, no verdict line |
| `check-x25519mlkem768-cpu-simd.shs` | 0 | `STATUS: PASS ...` | non-conforming verdict format (`STATUS: PASS`, not `PASS — <n> checked`); count never stated |
| `check-bootstrap-platform-handoff-readiness.shs` | **1** | `platform_acceptance_claimed=false` | exits 1 **mute** — same defect class as the trailing-default-param guard |
| `check-lint-census.shs` | 2 | `ERROR: no targets given ...` | exit 2 but non-conforming verdict text |

`SKIP_UNAVAILABLE` returning exit 0 is the highest-severity item here: it is
indistinguishable, to any caller reading only the exit code, from a run that
verified all 18/20 items. Per the project convention, absence of a backend is
absence of evidence and must be `ERROR — nothing was checked` (exit 2), or at
minimum a `PASS` line that STATES `0 checked`, which then trips the
n > 0 rule.

## Why these were not fixed in this pass

Whether `SKIP_UNAVAILABLE` should be ERROR or a recorded-skip PASS is a policy
call about the GPU/CPU-backend and crypto lanes' intent on a machine with no
such hardware, not a mechanical reporting fix. Changing it blind would alter
each guard's verdict, which the scripts lane was explicitly scoped out of.
Filed rather than guessed.

## Fixed in this pass

`scripts/check/check-native-trailing-default-param.shs` only — see that file's
header. Two defects: (1) `set -eu` + bare `test -x bin/simple` exited **1 with
zero bytes of output** from a worktree with no built compiler; (2) a caller's
`FIXTURE`/`SIMPLE_BINARY` env leaked into the `--selftest` recursion, so
`FIXTURE=missing.spl <guard>` aborted with "selftest failed" instead of the
real missing-fixture ERROR. Selftest extended from 7 to 8 fatal fixtures.

## Suggested order of work

1. `check-cpu-backend-artifacts` / `check-gpu-backend-layer-evidence` — the two
   proven fail-opens.
2. `check-bootstrap-platform-handoff-readiness` — mute exit 1.
3. The 16 category-A wired guards — apply the established
   `SIMPLE="${SIMPLE_BIN:-$ROOT/bin/simple}"` pattern plus a refusal to PASS
   when the binary predates the newest source it probes.

## 2026-11-09 re-census (release/1.0.0)

Re-derived against the current tree. Items 1–2 above and every guard in the
"Confirmed fail-open, by execution" table now emit conforming
`PASS —`/`FAIL —`/`ERROR — nothing was checked` verdicts with exit 0/1/2
(most via 0f5b67b79b4; the named repro target
`check-jit-unresolved-symbol-guard.shs` is sound by construction, KNOWN-RED
until the seed JIT is fixed).

Seven additional wired gates were made sound in this pass (all verified with
clean-PASS / sabotage-FAIL / environment-ERROR fixtures):

- `check-runtime-concat-nul.shs` — was `set -eu` mute abort + no verdict at
  all; now verdict-conforming. Its probe also gained the sibling-pattern
  `spl_panic` stub (`rt_text_clone_contract_selfcheck.c` et al. already do
  this) so it links `runtime_native.c` at all.
- `check-session-heap-reclaim.shs`, `check-tcp-write-nosigpipe.shs`,
  `check-allocation-registry-churn.shs` — same mute `set -eu` /
  exit-1-without-verdict shape; now verdict-conforming.
- `check-tui-standalone-closure.shs` — `error=` lines + mute exit 1, fixed
  `/tmp` scratch file; now verdict-conforming with mktemp scratch.
- `check-module-surface-hint-scan-fast-path.shs` — `error=` exits and
  non-conforming `STATUS: PASS`; now verdict-conforming.
- `check-trace-query-p0.shs` — mute `|| exit 2` git-plumbing paths and a raw
  spec-status exit with no guard verdict; now every exit path names a
  PASS/FAIL/ERROR verdict.

Remaining backlog: 63 of the 201 gates wired in
`config/check/must_check_gates.sdn` still lack a conforming verdict or FAIL
emitter (this count includes colon-style/`STATUS:` partial conformers; the
GPU/CPU-backend `SKIP_UNAVAILABLE` policy question above is still open).

## 2026-11-09 wave 2 (work/p3-gate-oracle2-20261109)

Eight more wired gates were made verdict-conforming in this pass (each
verified with a clean-tree run, a sabotage fixture FAIL (rc=1, verdict last
line), and a missing-input/unreadable-scan ERROR (rc=2) where applicable;
`sh -n` clean on all):

- `check-lib-common-no-os-import.shs` — hyphen-style `PASS/FAIL/ERROR -`
  verdicts (non-conforming per the em-dash convention) converted; the fs scan
  also piped grep into `extract`, so a grep hard-failure (rc 2) scanned as
  "0 imports" — now read directly, rc > 1 is ERROR.
- `check-bootstrap-stale-runtime-archive-selftest.shs` — hyphen-style verdicts;
  `mktemp -d || exit 2` mute abort now names an ERROR verdict.
- `check-bootstrap-phase-collect-failures.shs` — colon-style `PASS:`/`FAIL:`
  verdicts and `set -eu` mute aborts (mktemp, missing runner); every exit
  path now names a verdict, missing runner is ERROR, runner-shape change is
  FAIL. Verified against a sabotaged runner whose failure latch was erased
  (FAIL, rc=1).
- `check-shs-native-tool-boundary-preserved.shs` — hyphen-style verdicts
  converted. NOTE: honestly RED on this host before and after (boundary file
  INCLUDE/LIB form); only the verdict separator changed.
- `check-tracking-doc-registration.shs` — `PASS rows=…`/`FAIL rows=…`/`ERROR
  incomplete-scan` non-conforming verdicts converted; six mute `|| exit 2`
  paths (usage, root, missing db, shard merge, mktemp, find) now name ERROR
  verdicts; audit-engine crash (rc>=126) is ERROR instead of propagating a
  mute code. Its selftest (`test/01_unit/scripts/tracking_doc_registration_test.shs`)
  tokens updated to the new format. Still honestly RED (670 pre-existing
  registration findings, unchanged counts).
- `check-memory-deallocation-ownership.shs` — colon-style verdicts and
  `set -eu` mute aborts; an unreadable retired-API authority scan was
  misclassified as FAIL — now `ERROR — nothing was checked` (exit 2); PASS
  now states the invariant count (32).
- `check-runtime-log-hosted-probe-head.shs` — colon-style PASS and mute
  aborts (mktemp, missing cc, compile failure, probe failure, header
  mismatch); all now named. Non-Linux `SKIP:` exit 0 converted to ERROR
  exit 2 per the absence-of-evidence convention (the probe cannot run, so
  nothing was checked).
- `check-crypto-verify-symbol-collisions.shs` — `OK`/`FAILED` colon-style
  verdicts; the definition scan masked grep failures with `|| true`, so an
  unreadable/absent `src/` scanned as "0 definitions, clean" (fail-open) —
  grep rc is now read directly, rc > 1 is ERROR; unknown-option path emits
  an ERROR verdict.

Remaining backlog: 55 of the 201 wired gates (63 minus these 8). The
GPU/CPU-backend `SKIP_UNAVAILABLE` policy question remains open and is now
the largest single class in the backlog; gates needing binaries, GPU,
Windows, or QEMU machinery stay in the backlog per lane policy.

## 2026-11-09 wave 3 (work/p3-gate-oracle3-20261109)

Eight more wired gates were made verdict-conforming in this pass. Each was
verified with a clean-tree run (where the gate is green on this host), a
sabotage fixture FAIL (rc=1, verdict last line), and a missing-input or
unreadable-scan ERROR (rc=2) where applicable; `sh -n` and `bash -n` clean on
all eight. No gate's actual checks were weakened; two genuinely fail-open
grep paths now fail closed:

- `check-no-placeholder-callbacks.shs` — hyphen-style `PASS -` verdicts; the
  hit grep was piped through two filters, so a grep hard-failure (rc 2, e.g.
  an unreadable tree) scanned as "0 hits" and passed — the grep rc is now
  read directly, rc > 1 is ERROR.
- `check-tierless-std-js-imports.shs` — `PASS --`/`FAIL --`/`ERROR --`
  verdicts converted; the count grep piped into `wc` masked rc > 1 the same
  way — now read directly, ERROR; the selftest's unchecked `mktemp` now
  names an ERROR verdict.
- `check-enum-discriminant-convention-fence.shs` — hyphen-style verdicts;
  both source greps masked hard failures (one piped into `while`, one a
  `! grep -q` whose rc 2 read as "convention changed") — now ERROR.
  NOTE: honestly RED on this host before and after: `runtime_native.c`
  mentions `hash_variant_discriminant` in a prose comment and the
  bare-symbol grep trips on it; only the separator changed — the fence
  semantics were not touched.
- `check-product-private-repository.shs` — per-control `PASS <name>` lines
  and rejection paths that exited 1 with **no verdict at all**; every
  control now names a FAIL verdict on refusal and the run ends
  `PASS — 4 controls checked`; missing lib / mktemp failure is ERROR.
- `check-product-private-materialization.shs` — same shape: mute `exit 1`
  rejections and bare `set -eu` asserts; now named FAIL verdicts and
  `PASS — 9 controls checked`.
- `check-stage2-parent-runtime-inheritance.shs` — colon-style `PASS:` and
  `FAIL:` lines plus `set -eu` mute aborts (mktemp, assertion failures, the
  env-var leak check); every exit path now names a verdict,
  `PASS — 5 control(s) checked`.
- `check-stage2-parent-runtime-launcher.shs` — same; the refusal-reason grep
  and the selection-block extraction now name FAIL verdicts,
  `PASS — 6 control(s) checked`.
- `check-test-aggregate-rss-policy.shs` — `FAIL:` to stderr (so stdout's
  last line was not a verdict) and colon-style `PASS:`; missing
  perl/guard/mktemp paths were mute — now named ERROR. The env-override
  rejection runs in a subshell whose failure now propagates the verdict
  instead of a mute `set -eu` abort. NOTE: honestly RED on this host before
  and after: the watchdog's compiler ceiling moved (48 GiB) while the gate
  still asserts the old 8 GiB admission bounds — checks untouched; the run
  now fails closed with a named verdict.

Remaining backlog: 47 of the 201 wired gates (55 minus these 8). The
GPU/CPU-backend `SKIP_UNAVAILABLE` policy question remains open; gates
needing binaries, GPU, Windows, QEMU, rustc, or an admitted Stage-2 compiler
stay in the backlog per lane policy.




## 2026-11-09 wave 4 (work/p3-gate-oracle4-20261109)

Backlog re-derived from the live tree first: the gate registry grew since the
wave-1 count (many rows marked "wired 2026-11-09" from guard-wiring triage),
so the wired universe is now 245 unique gate scripts, of which 80 lacked a
conforming em-dash verdict at wave-4 start (the documented 47 was measured
against the smaller registry; the growth is newly wired gates, not a
methodology change).

Eight more wired gates were made verdict-conforming in this pass. Each was
verified with a clean-tree run (PASS, rc=0, verdict last stdout line), a
sabotage fixture (named FAIL, rc=1), and a missing-input/unavailable-tool
fixture (named ERROR, rc=2) where applicable; `sh -n` and `bash -n` clean on
all eight. No gate's actual checks were weakened:

- `check-watchdog-monotonic-budget.shs` — hyphen-style `ERROR -`/`FAIL -`
  verdicts emitted via `die` (stderr, exit 255) and a Test::More harness whose
  failures exited 255 with no verdict; now every exit names a verdict
  (exit 0/1/2), Test2 counters are read explicitly (`no_ending` prevents the
  Test::More END block from overriding the exit code), and 0 checks ran is
  ERROR.
- `check-no-unbounded-tcp-read-line.shs` — hyphen-style verdicts; the scan
  grep rc was swallowed by command substitution so an unreadable tree read as
  "0 files" — rc is now read directly, rc > 1 is ERROR.
- `check-mir-class-identity-raw.shs` — hyphen-style verdicts; the hit grep was
  piped through `xargs` inside command substitution so grep rc 2 (unreadable)
  scanned as "0 hits" fail-open — now a direct recursive grep, rc > 1 is
  ERROR, and 0 scanned files is ERROR.
- `check-bootstrap-channel-host-selection.shs` — `set -eu` mute aborts
  (mktemp, owner extraction, every assertion) and colon-style FAIL to stderr;
  now named verdicts, `PASS — 8 ... cases` + `PASS — 4 ... cases`, missing
  owner is ERROR.
- `check-committed-control-materialization.shs` — `set -eu` mute aborts and
  colon-style FAIL; fixture git/materialize failures are ERROR, materialize
  refusing a valid fixture is FAIL, `PASS — 15 ... assertions`.
- `check-stage4-continuation-receipts.shs` — `set -eu` mute aborts, FAIL to
  stderr, and a non-conforming final line; finalize/verify/cmp failures now
  name FAIL verdicts, missing libs/mktemp are ERROR,
  `PASS — 17 receipt-graph checks`.
- `check-submodule-branch-ancestry-fixture.shs` — `set -eu` mute aborts and
  bare `test` assertions; fixture git failures are ERROR, ancestry
  mismatches name FAIL, `PASS — 7 shallow-ancestry checks`.
- `check-bootstrap-stage2-resume-platform.shs` — `set -eu` mute aborts
  (extraction, contract grep, canonical-case refusal) and printf PASS;
  empty extractions are ERROR, contract-text drift is FAIL,
  `PASS — 24 platform path cases`.

Remaining backlog: 72 of the 245 wired gate scripts (80 minus these 8; the
201-gate figure is stale — the registry grew same-day). The
GPU/CPU-backend `SKIP_UNAVAILABLE` policy question remains open; gates
needing binaries, GPU, QEMU, rustc, lake, or an admitted Stage-2 compiler
stay in the backlog per lane policy.

## 2026-11-09 wave 5 (work/p3-gate-oracle5-20261109)

Backlog re-derived from the live tree first: 245 unique wired gate scripts,
72 non-conforming at wave-5 start (unchanged from wave 4 — waves 1–4 all
merged, 31 scripts fixed; the re-derivation reproduced the wave-4 count
exactly).

Eight more wired gates were made verdict-conforming in this pass. Each was
verified with a clean-tree run (PASS where green on this host, rc=0, verdict
last stdout line), a sabotage fixture (named FAIL, rc=1), and a
missing-input/unavailable-tool fixture (named ERROR, rc=2) where applicable;
`sh -n` and `bash -n` clean on all eight. No gate's actual checks were
weakened:

- `check-bug-difficulty-coverage.shs` — colon-style `PASS:`/`FAIL:` with the
  findings printed after the verdict line, ERROR to stderr, mute `exit 2` on
  a missing db, awk/grep exit statuses unreadable through pipes, and no
  vacuity guard for a parse that finds zero non-closed bugs; now em-dash
  verdict as the last stdout line (findings first), ERROR on missing db /
  awk failure / zero parsed rows, exit 0/1/2. NOTE: honestly RED on this
  host before and after: 830 of 1230 non-closed bugs lack difficulty rows —
  the check itself is untouched, the run now fails closed with a named FAIL.
- `check-requalification-control-state.shs` — colon-style PASS and `set -eu`
  mute aborts (mktemp, git init/commit, python3, fixture materialize/seal)
  plus FAIL to stderr; every exit path now names a verdict, missing
  tools/fixture failures are ERROR, `PASS — 18 qualification control-state
  assertions`.
- `check-llm-strict-host-prereq-doctor-contract.shs` —
  `STATUS: PASS`/`STATUS: FAIL` machine lines (the FAIL path ended stdout
  with a non-conforming line and never emitted `FAIL —`), hyphen-style
  verdicts, and an ERROR that went to stderr only; now the em-dash verdict
  is always the last stdout line (env evidence file unchanged), the mkdir
  mute abort names an ERROR, vacuity floor intact.
- `check-llm-finetune-setup-contract.shs` — same shape (34 contract cases);
  verdict block conformed, mkdir mute abort named ERROR.
- `check-llm-runtime-slang-setup-contract.shs` — same shape (41 cases).
- `check-llm-runtime-torch-setup-contract.shs` — same shape (33 cases).
- `check-shs-path-conversion-equivalence.shs` — hyphen-style verdicts
  converted to em-dash; exit statuses were already read directly (never
  through pipes) and the zero-assertion ERROR already existed, so only the
  verdict separator changed. Verified: sabotaged classifier selftest →
  `FAIL —` rc=1; unwritable TMPDIR → `ERROR —` rc=2; clean PASS — 2
  assertions (execution half honestly not-run: no cygpath on Linux).
- `check-split-impl-import-visibility.shs` — hyphen-style verdicts, an
  unchecked `mktemp -d`, and a mute `selftest || exit 2`; now em-dash
  verdicts, mktemp/selftest failures name ERROR, `--selftest` prints
  `PASS — selftest only, 3 fixtures`. NOTE: honestly RED on this host before
  and after: 6 new unimported split-impl calls vs the frozen baseline
  (105 total across 72 split types) — the check itself is untouched, the run
  now fails closed with a named FAIL.

Remaining backlog: 64 of the 245 wired gate scripts (72 minus these 8). The
GPU/CPU-backend `SKIP_UNAVAILABLE` policy question remains open; gates
needing binaries, GPU, QEMU, rustc, lake, or an admitted Stage-2 compiler
stay in the backlog per lane policy.

## 2026-11-11 re-derivation (lane ne4, batch p3-ne4-20261111)

Backlog re-derived from the live tree on release/1.0.0 tip (fa6366ca8bf5):

- Wired universe from `config/check/must_check_gates.sdn` + `rules.sdl` +
  hook/CI script references: **201 unique gate scripts** (the wave-4/5
  figure of 245 included transitive references; 201 is the directly
  wired set on this tree).
- Static scan for the conforming em-dash verdict token
  (`PASS —` / `FAIL —` / `ERROR —`): **59 of 201 wired gates have no
  em-dash verdict** in source. This is consistent with wave 5's "64 of
  245" once universe size is accounted for; no wave 6 has landed, so the
  backlog is materially unchanged since 2026-11-09 wave 5.
- The 2026-08-17 "Confirmed fail-open, by execution" table re-checked by
  source inspection: `check-cpu-backend-artifacts.shs` and
  `check-gpu-backend-layer-evidence.shs` now emit conforming verdicts on
  every path, including `ERROR — nothing was checked (N ... skipped as
  unavailable, 0 verified)` — the absence-of-evidence policy this doc
  demanded for SKIP_UNAVAILABLE is implemented (lines 47-59 and 141 of
  those scripts respectively).
- The GPU/CPU-backend `SKIP_UNAVAILABLE` policy question is therefore
  RESOLVED in implementation (unavailable -> ERROR exit 2), not open as
  this doc's 2026-08-17 text assumed.

Verdict: the census remains OPEN as a backlog tracker (59/201
non-conforming wired gates); the specific fail-open defects named at
filing are all fixed. Next wave (per the established pattern of 8 gates
per wave with clean-PASS / sabotage-FAIL / missing-input-ERROR fixtures)
is cache-lane scheduling, not done here.

## 2026-11-13 triage (P3 misc-a lane, work/p3-misc-a-20261113)

**OPEN-backlog (confirmed)** — ne4 re-derived: 59/201 directly-wired gates lack an em-dash verdict; the named fail-open defects are fixed (waves 1-5). Next wave is cache-lane scheduling.


---

## 2026-11-13 triage (live-P3 lane l1, work/live-p3-l1-20261113, base f790f7f266e)

**OPEN-backlog (confirmed)** — 59/201 directly-wired gates lack an em-dash verdict per ne4 re-derivation; the named fail-open defects are fixed (waves 1-5). Next wave is cache-lane scheduling, not done here.


## Update 2026-11-29

- **Lane 1C (`check-scripts`) re-derivation and fix:**
  - Re-derived `config/check/must_check_gates.sdn` wired universe: 278 unique scripts referenced, 58 lacking em-dash verdict tokens (`PASS —`/`FAIL —`/`ERROR —`).
  - Fixed `scripts/check/check-rt-free-abi.shs`: removed `rg ... || true` fail-open laundering, fixed regex false-positive matching `_insert_free` / trailing commas after `)`, added explicit `ERROR — nothing was checked` (`exit 2`) and `PASS —`/`FAIL —` em-dash verdicts. Verified clean-PASS (`PASS — 6 rt_free ABI checks passed`, `exit 0`), sabotage-FAIL (`exit 1`), missing-root-ERROR (`exit 2`), and `test/01_unit/runtime/rt_free_abi_contract_spec.spl` (1/1 PASS).
  - Remaining non-conforming wired backlog in `config/check/must_check_gates.sdn`: 57 of 278. Status remains `open` as the backlog tracker.

## 2026-12-13 SimpleOS atomic ownership and build plans

The atomic slot guard accepted comment-only assembly. It now delegates
shared host and AArch64/RV64 checks to the provider guard and verifies
x86 lock instructions at the start of assembly lines. The harden probe
guard previously accepted duplicate, conflicting mode fields and rejected
valid defaults under inherited path overrides. It now isolates defaults,
requires an unambiguous value per checked field and checks refusal status.
The seven cases in test/01_unit/scripts/simpleos_build_and_atomic_guards_test.shs
passed, including real host and cross compiler probes. Wider census open.

## 2026-12-14 Inventory errors and focused fixture selection

TODO 1277 has 29 remaining findings outside the 37-entry baseline, down
from 34. The baseline is unchanged. Comment-policy checks now distinguish
an empty change set (SKIP) from failed Git discovery. Differential checks
validate selected paths and manifest row counts. Nine comment-policy cases
and five differential inventory cases passed. The differential fixture
checks discovery with a stub driver and makes no compiler parity claim.

Phase 4 scheduling fixtures rejected partial discovery and counted six
regular receipt files. The sharded claim test checked both tables and
rejected a missing temporary directory. The focused shard harness passed
with an explicit tracked entry after its obsolete fallback was removed.

## 2026-12-14 Stage, release, Caret and backend guard inventories

TODO 1277 now tracks 25 findings outside the unchanged baseline. Fourteen
stage fixtures covered revision selection, partial discovery and spaced
paths. Six GitHub policy cases and six Caret cases checked inventory errors.
The Phase 5 self-test rejected empty and partial compiler scans and the
disconnected adapter mutation alongside the existing dispatch controls.

The live Phase 5 scan now reaches the direct Lean backend import in
src/compiler/90.tools/verify/source_model_v1.spl (TODO 1279). Both versions
of the live Caret check reported 746 present and 1156 missing file targets
(TODO 1280). Both checks still fail on this tree. No production stage
binaries were run for the stage inventory fixtures.

## 2026-12-14 Lean backend composition (TODO 1279)

The source-model worker now belongs to app/gen_lean. The Phase 5 live check
passed with 2983 nonempty compiler sources and 71 relocations. The new
backend spec exported a typed MIR module through the actual Lean plugin and
checked both namespace boundaries. All eight changed Simple files parsed
after repairing the missing colon in the fixed-array spec.

The Linux compiler-library interpreter passed nine source-model worker
examples. Six failed at MirLowering.new_for_target in
enum_semantic_lowering_v1.spl before export. The direct plugin test does
not qualify full source export. A matching self-hosted CLI was unavailable.
The unit graph showed no new upward imports. The two new forward edges
to c-tools and c-semantics are declared. Unrelated graph and inventory
drift remains outside this change.

## 2026-12-14 Startup, trait and evidence guard coverage

TODO 1277 now has 19 findings outside the unchanged baseline. The live
trait guard counted 3214 nonempty compiler files. Caret checked 19 push
scripts. The dedicated-host structural check read 231 backend files and
both CRT variants while keeping the Stage 4 stdout marker intact.

Sixteen isolated controls covered partial traversal, spaced paths, empty
inventories and negative wiring cases. The Linux diagnostic adapter checked
six bundles, the matrix collector rejected the specific missing FreeBSD
owner, and all nine retention scenarios passed. These are host tests.
They do not establish guest execution or rendered output.

## 2026-12-14 Structural mutations, source scanning and link evidence

TODO 1277 now tracks 13 findings outside the existing baseline. The M3
suite rejected 25 mutations and the reverse-reference suite rejected 14.
The checks follow the current parse support owner, conditional path
comparison and indexed SCC publisher. Both suites require a rejection
status of 1 and count only mutations that actually changed the source.

Three controls covered unexpected checker exits and duplicate line cursors
in one scanner. The host allocation model passed for two distinct scanners.
Four SCV driver controls covered empty expectations and partial command
results. Seven font inventory controls stopped at compiler invocation.
Six link-plan controls used compiled fixture objects. Full SCV execution,
font raster parity and live GPU execution were outside these controls.

## 2026-12-14 Provider, policy, kernel matrix and bootstrap inventories

Five findings remain outside the unchanged baseline in TODO 1277. The
self-review policy check passed with Node 22 and 861 local files. Ten
kernel matrix controls, eight provider controls and thirteen bootstrap
inventory and SDK cases passed. A real object with a receiver reference
and an unreadable symbol table exercised the object checks. These controls
do not run a Windows build, kernel matrix or full six-root compiler job.

The separate receiver admission contract still fails on the missing
LLVM probe call in bootstrap-from-scratch.sh. The base revision lacks
that call too. TODO 1281 tracks bootstrap integration and provenance.

## 2026-12-14 Five remaining scan findings outside the baseline

The full scan passed across 238 guards, with 37 existing baseline entries
and zero new findings. TODO 1277 remains open for those entries and the
separate PID and unsafe-call drift.

The uncached C syntax check on 1be5ebad8aa compiled 470 files and skipped
32 for unavailable dependencies. The first run had failed on four vector
sources and one freestanding probe under the host target. The check now
selects NEON and RVV targets explicitly and exercises the UART probe for
ARM32, AArch64 and RISC-V. Three independent branch mutations failed as
expected. Eight C inventory controls and 28 PR-fast controls passed.

Eight macOS evidence controls, fourteen guest-script controls and thirty
RISC-V render self-test fixtures passed. These cover the checkers only.
No VM, real display, notarization or signing service was used.

### 2026-12-14 — Six guard inventories

The census checked 238 scanning guards with 31 baseline entries remaining and zero new findings. The bootstrap scan covered 17,747 files. The JIT scan covered 154 codegen and 384 runtime files after registering three string exports and checking 11 compiler-owned process bridges separately.

Strict extern registration still reports 1,455 unregistered sites among 15,413 declarations. API review has 110 additions (TODO 1282). Caret traced 1,220 of 1,497 symbols with stale rows (TODO 1283). Full parity needs the missing upstream Claude source checkout. These are outstanding checks.

### 2026-12-14 — Public evidence and native discovery

The public evidence check scanned 125 files. Seven public evidence controls, ten hygiene controls and nine native discovery controls passed. Native builds were outside these fixture checks. The census now lists 27 exceptions across 238 guards. The bootstrap portability entry matches quoted workflow assertions and remains recorded for classifier review.

### 2026-12-14 — Final scan exceptions

The scan census covered 225 guards with no exceptions. The last ten entries
covered provider freshness, source manifests, matrix discovery, FPGA inputs,
manual layout and targeted Chrome and library lookups. Seven regression suites
passed 78 cases. The hosted WM self-test checked 11,805 sources. The strict
manual inventory counted 18,545 manuals with zero misplaced executable specs.
A failed CUDA device probe now fails a required CUDA check even with cached
libraries present.

The separate silent failure audit at `5ecfeba4186` reported 1,403 findings
outside its baseline across 12,055 sites. None named a changed script. TODO
1277 retains that work and the earlier budget, PID and unsafe-call findings.
These checks do not verify live GUI, board or accelerator execution.

## 2026-12-16 Wave 4 Lane N (`work/rel100-check-scripts-vacuity-20261216`, `IMPL_SHA` `01b3286398b0`)

Re-derived unique top-level `scripts/check/*.shs` wired in
`config/check/must_check_gates.sdn`: **313** scripts, **50** lacking conforming
em-dash verdicts (`(PASS|FAIL|ERROR) —`) at Wave 4 Lane N start (plus 1 of 2
under `scripts/check/tests/*.shs`).

Hardened **10** self-contained wired check scripts with conforming em-dash
verdicts (`PASS — <N> ...` exit `0` with nonzero count guard, `FAIL — ...` exit
`1`, `ERROR — nothing was checked: ...` exit `2`), direct exit-code checks
without pipeline or `|| true` swallowing, explicit missing/unreadable/empty
input rejection, and `ROOT_DIR` override support without adding any new
`scripts/check/*.shs` files or host-construct regressions:

- `scripts/check/check-windows-async-stdio-transport.shs` — converted hyphen
  verdicts to em-dash; replaced `grep -rlE ... | grep -vE ...` pipeline
  swallowing with NUL-free file-list enumeration via `find` + direct `grep` and
  `awk` exit-code checks (`rc > 1` -> `ERROR` `exit 2`, even when earlier files
  succeeded); handled spaces in paths and strict `--root` parsing; `--selftest`
  checks 6 fixtures.
- `scripts/check/check-stage3-resume-source-policy.shs` — converted hyphen
  verdicts to em-dash; checked `grep` exit codes directly (`rc > 1` -> `ERROR`
  `exit 2`), validated `--root` and sourced helper presence, checked `sed`/`grep`
  errors in `--selftest` (4 fixtures).
- `scripts/check/check-poll-unwrap-bl-edges.shs` — converted hyphen verdicts to
  em-dash; read `count_edges` `awk` exit status directly instead of
  `set -- $(count_edges ...)` swallowing read failures into `set -u` mute exits;
  validated numeric fields and CLI arity (`--selftest` 3 fixtures).
- `scripts/check/check-native-smoke-fixture.shs` — converted hyphen verdicts to
  em-dash; guarded missing flag arguments, file/dir setup failures, and
  `--diagnostic` `grep` `rc > 1` errors as `ERROR` (`exit 2`; `--selftest` 8
  fixtures).
- `scripts/check/check-llm-acceptance-trial.shs` — converted hyphen verdicts to
  em-dash; prevented `awk` `rc >= 2` read/fatal errors from being misclassified as
  `FAIL` (`exit 1`); added `ROOT_DIR`/`LLM_ACCEPTANCE_FIXTURES` overrides and
  checked fixture existence + `sed`/`awk` exit codes in `--selftest` so missing
  fixtures emit `ERROR` (`exit 2`) instead of vacuously passing negative cases.
- `scripts/check/check-stdlib-invoking-tree-wins.shs` — converted double-hyphen
  verdicts to em-dash; added `ROOT_DIR` override, safe `${1:-}` option parsing,
  `trap` cleanup, execution-error (`rc=126/127`) `ERROR` (`exit 2`) handling, and
  expanded `--selftest` to 3 fixtures (foreign fail, winner pass, missing error).
- `scripts/check/check-bootstrap-user-collect-parent.shs` — replaced `set -eu`
  mute aborts, stderr-only `FAIL`, and `grep` `rc=2` fail-open/misclassification
  with em-dash `PASS`/`FAIL`/`ERROR` verdicts, `--root`/`ROOT_DIR` support, and a
  5-invariant count guard.
- `scripts/check/check-bootstrap-deploy-generation-authority-contract.shs` —
  replaced `set -eu` mute aborts and stderr-only `FAIL` with em-dash verdicts;
  fixed the vacuous `shasum -a 256 | awk` stub (which yielded `"" == ""` when
  `shasum` was absent) by using `host_sha256_file` from `scripts/lib/host.shs`
  with non-empty digest validation (`8` controls checked).
- `scripts/check/check-electron-simple-web-layout-render-lane-selftest.shs` —
  replaced `set -eu` mute aborts and non-conforming verdicts with em-dash
  `PASS`/`FAIL`/`ERROR` verdicts, `ROOT_DIR` override, `grep` `rc > 1` checks,
  and a positive case-count guard (`9` cases checked).
- `scripts/check/bootstrap_compiler_headroom_test.shs` — replaced `set -eu` mute
  aborts and stderr-only `FAIL` with em-dash `PASS`/`FAIL`/`ERROR` verdicts,
  `ROOT_DIR` override, `perl` extraction error checks, and `grep` `rc > 1`
  checks (`27` controls checked).

Verification:
- `test/01_unit/scripts/check_scripts_vacuity_wave_test.shs`: **50/50** hermetic
  cases passed (`PASS` `rc=0`, sabotage `FAIL` `rc=1`, missing/unreadable/empty
  input & `grep`/`awk` error `ERROR` `rc=2` across all 10 scripts).
- Live `sh scripts/check/check-electron-simple-web-layout-render-lane-selftest.shs`:
  `PASS — 9 bitmap gate lane contract case(s) checked (no rendering/parity claim)`.
- Red/green mutation tests: (1) weakened partial `grep` `rc > 1` check in
  `check-windows-async-stdio-transport.shs` -> caught by `s1-error-partial-grep`
  (`rc=1`); (2) weakened forbidden-pattern check in
  `check-bootstrap-user-collect-parent.shs` -> caught by `s7-fail-forbidden-pattern`
  (`rc=1`); restored both and re-verified 50/50 `PASS`.
- Remaining backlog in `config/check/must_check_gates.sdn`: **40/313** unique
  top-level `scripts/check/*.shs` still lack em-dash verdicts. Row stays `open`.

## 2026-12-16 Wave 7 Lane V (`work/rel100-vacuity-b2-20261216`, `IMPL_SHA` `264df8bd25c9525b180c465dd05432cc3fb16bc1`)

Re-derived unique `scripts/check/**/*.shs` wired in `config/check/must_check_gates.sdn`:
**315** scripts total (**313** top-level `scripts/check/*.shs` plus **2** under
`scripts/check/tests/*.shs`), **28** missing em-dash verdicts (`PASS —` / `FAIL —` /
`ERROR —`) at Wave 7 Lane V start.

Hardened **14** additional wired scripts with zero overlap with prior wave suites
(`gate_oracle_verdicts_wave_test.shs`, `check_scripts_vacuity_wave_test.shs`,
`gate_oracle_verdicts_wave2_test.shs`):

- `scripts/check/check-bootstrap-native-command-alias.shs` — added `--root`/`ROOT_DIR`,
  replaced `ln -s` with `host_symlink`, eliminated `set -eu` mute exits, and added
  em-dash `PASS —`/`FAIL —`/`ERROR —` (`exit 0/1/2`) verdicts.
- `scripts/check/check-stage2-publication-commit.shs` — replaced mute `exit 64` /
  missing-facade aborts with `ERROR —` (`exit 2`), preserved stderr refusal token,
  and added em-dash `PASS —`/`FAIL —` verdicts (`exit 0/1`).
- `scripts/check/check-ctype-benchmark-enforcement.shs` — converted from `bash`
  (`local`, `set -euo pipefail`) to pure POSIX `sh`, added `--root`/`ROOT_DIR`,
  checked `cmp`/`grep`/`sed` return codes directly, and added em-dash verdicts.
- `scripts/check/bootstrap_compiler_ceiling_transport_test.shs` — added `--root`/`ROOT_DIR`,
  resolved `python3` before resetting `PATH`, handled MSYS POSIX/Windows `path` vs
  `PATH` cleanly, checked extraction/awk/python exit codes, and added em-dash verdicts.
- `scripts/check/check-bootstrap-phase4-module-collection.shs` — added `--root`/`ROOT_DIR`,
  replaced `set -eu` mute aborts and `grep | sed` pipeline swallowing with direct
  status checks, `host_symlink`, and em-dash `PASS —`/`FAIL —`/`ERROR —` verdicts.
- `scripts/check/check-stage2-candidate-requalification.shs` — added `--root`/`ROOT_DIR`,
  replaced `exit 64` and `set -eu` mute aborts with `ERROR —` (`exit 2`) and
  em-dash `PASS —`/`FAIL —` verdicts across all 3 modes.
- `scripts/check/check-caret-suite-bootstrap.shs` — fixed `|| true` and `grep | sed`
  swallowing in `results_are_green`, `assert_spec_scenarios`, and
  `expectations_match_scenarios`, propagated `rc=2` through self-test helpers,
  added `CARET_STAGE4_SSPEC_CHECKER` override, and conformed all verdicts to em-dash.
- `scripts/check/check-external-must-check-receipt.shs` — eliminated `|| true` and
  `sha256sum | awk` / `git ls-tree | wc` swallowing, verified git worktree/tool
  prerequisites (`ERROR —` `exit 2`), preserved semantic refusal tokens, and
  conformed verdicts to em-dash without regressing `check-shs-host-constructs`.
- `scripts/check/check-font-catalog-pointer-release-perf.shs` — added `--root`/`ROOT_DIR`
  and `FONT_CATALOG_PRLIMIT`/`FONT_CATALOG_TIME_BIN` overrides, routed `ERROR —` to
  stdout (`check_untestable`), checked `grep` `rc > 1` directly, and conformed
  verdicts to em-dash.
- `scripts/check/check-stage3-hir-retained-parser-rss.shs` — added `--root`/`ROOT_DIR`,
  fixed `|| true` on `grep -Ec`, checked probe/time/awk errors (`ERROR —` `exit 2`),
  and conformed verdicts to em-dash.
- `scripts/check/check-test-runner-cover-admission.shs` — added `--root`/`ROOT_DIR`,
  replaced hardcoded `build/` scratch path with `mktemp -d` + `trap` cleanup,
  checked `SIMPLE_BIN`/runner existence and `grep` `rc > 1` (`ERROR —` `exit 2`),
  and conformed verdicts to em-dash (`6` cases).
- `scripts/check/check-transient-scope-reclaims.shs` — added `--root`/`ROOT_DIR` and
  `TRANSIENT_SCOPE_TIME_BIN` override, validated `awk`/numeric receipts, and
  converted double-hyphen verdicts to canonical em-dash `PASS —`/`FAIL —`/`ERROR —`.
- `scripts/check/check-scv-inventory-resource-profile.shs` — added `--root`/`ROOT_DIR`
  and `SCV_TIME_BIN`/`SCV_TIMEOUT_BIN`/`SCV_TIME_STYLE` overrides, added `trap`
  cleanup, separated tool/missing-input `ERROR —` (`exit 2`) from validation
  `FAIL —` (`exit 1`), and added `PASS —` (`exit 0`).
- `scripts/check/check-cache-identity-formal-proofs.shs` — added `--root`/`ROOT_DIR`,
  checked theorem file/grep `rc > 1`/Lean runner errors (`ERROR —` `exit 2`), and
  conformed `--self-test` and full mode to em-dash `PASS —`/`FAIL —`/`ERROR —`.

Verification:
- `sh test/01_unit/scripts/check_scripts_vacuity_wave2_test.shs`: **63/63** hermetic
  cases passed (`PASS` `rc=0`, sabotage `FAIL` `rc=1`, missing/broken/error `ERROR`
  `rc=2` across all 14 scripts).
- Red/green mutation tests: (1) weakened `openssl dgst` signature check (`|| true`)
  in `check-external-must-check-receipt.shs` -> caught by `s8-fail-tamper` (`rc=1`);
  (2) weakened `max_rss_kib -gt RSS_MAX_KIB` check (`if false`) in
  `check-font-catalog-pointer-release-perf.shs` -> caught by `s9-fail-rss` (`rc=1`);
  restored both and re-verified `63/63 PASS`.
- Remaining backlog in `config/check/must_check_gates.sdn`: **14/315** unique
  `scripts/check/**/*.shs` missing em-dash verdicts (down from **28/315**). Row remains `open`.

## 2026-12-16 Wave 9 Lane Z1 (`work/rel100-gate-oracle-final13-20261216`, `IMPL_SHA` `164bc9c2e8615caa37aae0c818c62565e4f05bf9`)

Re-derived unique `scripts/check/**/*.shs` wired in `config/check/must_check_gates.sdn`:
**315** scripts total, **14** missing em-dash verdicts (`PASS —` / `FAIL —` / `ERROR —`)
at Wave 9 Lane Z1 start.

Hardened the final **13** remaining `config/check/must_check_gates.sdn` scripts
(excluding `scripts/check/check-simpleos-ssp-linkage.shs`, owned by PR #17929) to pure
POSIX `sh` with canonical em-dash `PASS —` (`exit 0`), `FAIL —` (`exit 1`), and
`ERROR — nothing was checked (...)` (`exit 2`) verdicts, `--root`/`ROOT_DIR` overrides,
and fail-closed missing-prerequisite / zero-checked-item guards:

- `scripts/check/bootstrap-stage3-seed-target-pruning-self-test.shs`
- `scripts/check/bug-claim.shs`
- `scripts/check/check-freebsd-phase2-test-runner-contract.shs`
- `scripts/check/check-jit-runtime-symbol-manifest.shs` (plus `test/01_unit/scripts/jit_runtime_symbol_manifest_test.shs` updated to em-dash tokens, `8/8 PASS`)
- `scripts/check/check-linux-capacity-containment.shs`
- `scripts/check/check-linux-phase2-test-runner-contract.shs`
- `scripts/check/check-process-v4-group-admission.shs`
- `scripts/check/check-runtime-link-completeness.shs`
- `scripts/check/check-seed-process-group-spawn.shs`
- `scripts/check/check-webgpu-runtime-export-ownership.shs`
- `scripts/check/check-windows-coff-compat-alias-gc.shs`
- `scripts/check/test-item5-app-runner-preflight.shs`
- `scripts/check/todo-claim.shs`

Verification:
- `sh test/01_unit/scripts/gate_oracle_verdicts_final13_test.shs`: **58/58** hermetic
  cases passed (`PASS` `rc=0`, sabotage `FAIL` `rc=1`, missing/empty/unsupported-host
  `ERROR` `rc=2` across all 13 scripts).
- Existing & live checks: `jit_runtime_symbol_manifest_test.shs` (`8/8 PASS`),
  `check-llvm-nm-resolve-selftest.shs` (`PASS`), `bug-claim.shs --selftest` (`PASS`),
  `todo-claim.shs --selftest` (`PASS`), `check-bug-claim-sharded-show.shs` (`PASS`),
  `bug-claim.shs reap --report` (`PASS — 3658 bug row(s) checked, 0 abandoned fixing bug(s)`),
  `todo-claim.shs reap --report` (`PASS — 1246 todo row(s) checked, 65 abandoned working todo(s)`),
  `check-linux-phase2-test-runner-contract.shs` (`PASS — 23 check(s) run, 0 failed`),
  `bootstrap-stage3-seed-target-pruning-self-test.shs` (`PASS — 16 stage3 seed target-pruning check(s) passed`),
  `test-item5-app-runner-preflight.shs` on Windows (`ERROR — nothing was checked (required time tool not found: /usr/bin/time)`, `rc=2`).
- Red/green mutation tests: (1) weakened 0-bug-row guards in `bug-claim.shs` -> caught by
  `s2-error-empty-db` (`rc=1`); (2) weakened `pass_count -eq 2` check in
  `check-seed-process-group-spawn.shs` -> caught by `s9-fail-silent-probe` (`rc=1`);
  reverted both and re-verified `58/58 PASS`.
- Remaining backlog in `config/check/must_check_gates.sdn`: **1/315** unique
  `scripts/check/**/*.shs` missing em-dash verdicts (down from **14/315**; only
  `scripts/check/check-simpleos-ssp-linkage.shs` remains outside this PR in PR #17929).
  Remaining unwired scripts and `TODO 1277` backlog stay tracked; row remains **`open`**.


## 2026-12-17 (`carbon-bugclose-20261217`, `linux_aarch64`, `source_sha=460ab09f30e`)

- Re-derived unique `scripts/check/**/*.shs` wired in `config/check/must_check_gates.sdn`: **317** wired scripts total. `scripts/check/check-simpleos-ssp-linkage.shs` now emits canonical em-dash verdicts; the sole remaining wired script lacking em-dash verdicts was `scripts/check/check-called-but-undefined-functions.shs` (ASCII hyphen `PASS -`/`FAIL -`/`ERROR -`).
- Hardened `scripts/check/check-called-but-undefined-functions.shs`: converted all verdicts to em-dash `PASS —`/`FAIL —`/`ERROR —` (exit `0`/`1`/`2`), added missing-argument validation on `--root`/`--baseline`, replaced predictable `$$` temp paths with `mktemp -d` + `trap`, and checked `git ls-files`/`find` exit codes directly.
- Updated `test/01_unit/scripts/called_but_undefined_functions_gate_spec.spl` and generated `doc/06_spec/01_unit/scripts/called_but_undefined_functions_gate_spec.md` (`0` stubs):
  - `SEED` (`7822808a`) `called_but_undefined_functions_gate_spec.spl`: **3/3 PASS**.
  - Direct gate checks: `--selftest` `PASS —` (`rc=0`), missing `--root` arg / missing baseline `ERROR — nothing was checked` (`rc=2`), sabotage fixture `FAIL — 1 row(s) scanned, new=1 stale=0` (`rc=1`), `check-shs-host-constructs.shs` `PASS — 2701 script(s) checked, 565 baselined file(s), 0 regressed`.
  - `sh scripts/check/check-vacuous-specs.shs --selftest`: **24/24 PASS**.
- Wired conformance in `config/check/must_check_gates.sdn`: **317/317** (`0` missing).
- Unwired wider directory census (`scripts/check/**/*.shs`): **935/1828** scripts still lack em-dash verdicts (plus `TODO 1277` backlog), so the census row remains **`open`**.
