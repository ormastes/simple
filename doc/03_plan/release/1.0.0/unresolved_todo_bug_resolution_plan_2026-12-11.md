# Release 1.0.0 unresolved TODO and bug resolution — SPipe execution plan

Status: **planning and administrative triage only; release verification NOT RUN**.
Source snapshot: `release/1.0.0 @ b3f08b5c10b3ba7d5eabf8dc158310b75e1b43db`.
Original decision snapshot: `263b4e0386038f9744684b1d90f5826ef02feac1`, 2026-12-11 18:46:05 KST.

This plan supplements the existing implementation/maintenance plans rather than
taking their claims. [Exact item register](unresolved_todo_bug_register_2026-12-11.sdn)
assigns every unresolved ID to one primary queue. It is a planning projection,
not a tracker, claim, verification verdict or duplicate of acceptance criteria.
The original owning TODO row, bug shard and report remain authoritative.

## Reconciliation receipt

Extracted both pinned Git trees into disposable directories and ran each tree's
`scripts/check/bug-db-shard.shs merged` over the archived legacy and shard tree.
Counted unique valid IDs from TODO and both merged bug tables, respecting quoted
fields and status/priority boundaries. The three tracker paths
(`todo/todo_db.sdn`, `bug/bug_db.sdn`, `bug/db/`) have no Git diff between the
two commits. No new, removed, reopened or status-changed IDs between these pins.
The shared local checkout was not used as release authority; Astra noted a
local-only reopened #698 at a44310af0c81.

| Status | TODO | Bug |
|---|---:|---:|
| Open | 145 | 275 |
| In progress / fixing | 30 | 4 |
| Blocked | 255 | 12 |
| Awaiting verification (including wait-verify) | 0 | 634 |
| Deferred | 0 | 1 |
| Unresolved | 430 | 926 |
| Terminal | 521 | 2,485 |
| Valid total | 951 | 3,411 |

The register's 1,356 distinct tracker/ID keys match the six queue counts.
Its last-claim columns are historical tracker observations, not proof of
current liveness. Refresh claims, heartbeats, pending PRs and release SHA at
the start of each execution batch. No claim was acquired or released.

| Queue | TODO | Bug | Accountable lane / next step |
|---|---:|---:|---|
| 1 Existing work | 32 | 4 | Existing owner; reconcile current PR and residual criterion |
| 2 Closure review | 0 | 2 | Diagnostics / source-guard owners; admitted release runner |
| 3 Open triage | 90 | 273 | Relevant feature owner; classify source fix vs remaining implementation |
| 4 Host followups | 53 | 0 | Original host operator; preserve paired bug criterion |
| 5 Verification | 0 | 634 | Fix owner + matching artifact/host verifier |
| 6 Blocked/deferred | 255 | 13 | Dependency owner; explicit resume event or release exception |

## Bounded execution waves

1. **W0 reconciliation and owner routing (this change):** validate exact queue
   partition, assess the first retirement candidates below, record blockers.
2. **W1 P0:** preserve #952/#953 in-progress claims
   `antigravity-win-rel100-736605f6`. The six P0 verification records with
   last claim `goal-a-a0-2` remain with that verification lane until its owner
   confirms release or transfer. The macOS full-graph record's last claim is
   released; macOS operator must accept ownership. Reserve the required
   Cosmos+/OpenSSD fixture for #185, Linux showcase host for #198, and macOS
   ARM64 producer for #320 (jobs=8, peak RSS <1,000,000,000 bytes).
   A matching producer run can satisfy multiple existing receipts, but each
   original acceptance criterion is evaluated independently.
3. **W2 closure-first review:** complete the first batch below before claiming
   fresh P2 implementation. Never interpret a terminal-sounding report header
   as release execution evidence.
4. **W3 P1 then remaining work:** route unclaimed open implementation through
   seed/Phase 1 only, special-environment, P0/P1, common bootstrap (Linux only
   where accepted), then remaining common lanes. Link
   [Plan 2](plan2_p0_p1_release_priority_parallel_2026-12-11.md),
   [Plan 3](plan3_special_environment_bootstrap_2026-12-11.md), and
   [Plan 4](plan4_common_bootstrap_linux_plan_2026-12-11.md) with its
   [review replan](plan4_common_bootstrap_linux_carbon_review_replan_2026-12-11.md).
   Their historical open counts are not new claims. In particular B1–B4 from
   Plan 2 are now verification-pending; reconcile existing fix evidence instead
   of reimplementing. Preserve #759/#913/#1103 host holds.
5. **W4 verification:** batch by compatibility of exact producer, stage,
   source, OS/architecture and fixture; P0 then P1 then P2/P3. For host-linked
   TODOs #1151–1203 credit a shared run once, but retain both ID outcomes.
   Existing source/metadata evidence is not a substitute for qualified runtime.
6. **W5 blocked/deferred:** name owner, dependency, resume event, remaining
   criterion and any approved scope exception; no automatic status transition.

Astra high-reasoning planning review independently confirmed the unchanged
remote tracker snapshot, five unresolved P0 TODOs, historic Plan 2 dependencies
and active maintenance claims. Its recommendations: retain #42 pending seed
deployment, review individual superseded maintenance packets under #952 and
#957 without closing parents, and do not assign before checking claims.
This is a planning review, not a broker-admitted release review.

## First administrative batch: disposition recorded

| Record | Evidence at pin | Disposition and resume gate |
|---|---|---|
| #509 / #885 | Both blocked; #509 depends on #508, source backports already absent; #885 retains owner Claude, #882 non-hand linker lineage, Linux VERIFY and digest | HOLD both; consolidation candidate only after owner confirms equivalent artifact/obligation. Transfer all evidence, prerequisites and ownership to #509 before closing #885; preserve external lane retirement. |
| Two open P2 closure candidates in queue 2 | Both reports describe fixes but explicitly lack qualified execution; relevant tracked source/spec/report paths unchanged since original decision pin | HOLD open. Deployed Windows `bin/simple.exe --version` identifies Rust bootstrap seed (build 1343b77bbaa783bb426683cbf50eb8654bed251d), not admitted product runner; no deployed release runtime on this host. |
| #42 / #43 | Both blocked on corrected seed deployment; separate source locations | HOLD; require admitted deployment receipt and verify separate EOF behavior, then retire workarounds in their owner lanes. |
| #952 / #957 | Astra identified registration packet 2812c0dd5762 superseded by PR #15294; source-only packet 9f1db318 by 9dba095f521e + 036169a00c6f | REVIEW packet-level ancestry and coverage against maintenance ledger; retain both parent records and runtime-held work. |
| #517 | Recorded post-1.0.0 deferral, not cancelled requirement | HOLD; approved exception does not reduce unresolved count. |
| Library import census | Existing narrowed report retains in-development module re-merge work | HOLD open; retain live criterion. |

Queue 2 exact acceptance anchors:
- `test/02_integration/app/diagnostics/check_diagnostics_contract_spec.spl`:
  deployed CLI text/JSON formatting, exit codes and unresolved-import warning.
- `test/01_unit/compiler/hir/symbol_table_dict_get_source_spec.spl` and
  `test/01_unit/compiler/hir/module_lowering_dict_keys_source_spec.spl`:
  compatible runner, real assertion execution, correct owner paths and sorted
  traversal. Also run any remaining source guards named in the original report.

Result: **zero unconditional deletions, zero closures, zero tracker edits**.
The seed identity observation is a blocker, not a failed product test.

## SPipe evidence and landing protocol

Use one isolated worktree and disjoint claimed path scope. Reconcile the row's
latest report, claim, PR and exact artifact before running its existing SSpec.
Each execution receipt contains tracker ID, acceptance identifier, source SHA,
host/triple, producer stage/digest, actual mode, command/exit, assertion counts,
log URI and reviewer. Missing prerequisite = BLOCKED/NOT_RUN; partial source
fix = verification pending; failed acceptance = return to owner for fixing.
Never automate vulnerability reproduction or offensive workflows; route
security-sensitive items to authorized defensive review and remediation.
No test placeholders, source-text proxy PASS, or seed substitution.

For retirement, verify a release decision removed the requirement and all
caller/platform/successor obligations transferred or ended. Preserve ID and
history in terminal notes; bug status is written to its owning sealed shard,
with report synchronized. No physical purge without separate proven data-error
decision and durable tombstone/identity/reference protection. Confirm no
unrelated ID changes, orphan claim, stale seal, or resurrection; run shard
merged/changed/check/count, closure evidence and TODO integrity checks on the
candidate change. Tracker transitions must be evidence-backed and reviewed.

Bound each batch: one discovery pass, at most six changed verify/fix cycles,
one confirmation of previously unverified acceptance. Do not repeat PASS.
SPipe release plugin's generic session planner currently rejects the repository
target `refs/heads/release/1.0.0` (requires release/X.Y), and the local
session-start token is absent. Use the repository's authorized isolated Git PR
workflow for planning changes; never directly mutate protected refs or claim
SPipe admission. No release tag or publication is authorized by this plan.

Completion: every unresolved ID has accepted closure evidence or a named
accountable owner, exact remaining criterion and dependency. Report counts of
verified/obsolete/duplicate closures, new/reopened IDs, blocked/deferred and
verification debt separately after each batch. Only actual tracker terminal
transitions reduce the unresolved total. Release only after formal verify PASS
and separate publication authorization.


## W0 retirement execution delta — 2026-12-11

Refreshed upstream release pin: `d1aea57701b9ea434560b9d4416da9b451643a48`.
The bug DB paths are unchanged from the register pin; TODO #462 gained a
progress note without an ID/status change. The register remains the original
planning snapshot, not a moving tracker view.

Astra independently confirmed administrative retirement of
[arm64_attested_build_rejects_rust_seed_by_design_2026-09-01](../../../08_tracking/bug/arm64_attested_build_rejects_rust_seed_by_design_2026-09-01.md):
the prior STALE decision is an ancestor and its referenced scripts are
unchanged. Last claim is released, no exact-ID open release PR found, and
the open ARM64 WM/Vulkan record preserves the remaining Stage 4 and
original-platform firmware acceptance. The owning shard and matching report
are updated together, and the original ID/history is retained.

The canonical shard write/merged/changed dry run found exactly one changed
bug ID, with all 3,411 valid IDs preserved. Candidate count effect:
P3 open bugs 158 -> 157; total unresolved bugs 926 -> 925; terminal bugs
2,485 -> 2,486. No physical row deletions, no fix credited, no product
verification claimed. This count is a candidate projection until the
tracker change lands; the original release baseline remains authoritative.
The other inspected records (stale 148-spec cluster, FPGA tracker, library
import census and board Vulkan independence) retain live obligations and
must not be retired on their titles alone.

## Release queue refresh — 8ac7f4678e47

The [refreshed SDN register](unresolved_todo_bug_register_refresh_2026-12-11.sdn)
pins `8ac7f4678e47cbf39f936863a10c5d6cf2729627` and retains all 53 exact host
links. Canonical shard overlay and unique valid-ID recount show TODO #462
closed upstream, four P2 numeric/compiler bugs moved from open to fixing,
and no added or removed IDs. Those four claims must stay with their owners.

| Queue | TODO | Bug |
|---|---:|---:|
| Existing work | 32 | 8 |
| Closure review | 0 | 2 |
| Open triage | 89 | 269 |
| Host-specific | 53 | 0 |
| Verification | 0 | 634 |
| Blocked/deferred | 255 | 13 |

Upstream total: 429 TODOs + 926 bugs = 1,355 unresolved. Candidate ARM64
retirement would reduce that total to 1,354 (925 bugs), pending landing.
See the [21-record verification review](unresolved_todo_bug_verification_review_2026-12-11.md)
for evidence-backed hold dispositions and artifact-specific resume gates.
No active owner was replaced and no historical test receipt was inflated
into release acceptance.

## Windows host follow-up #1153 — measured

The ARM64 retirement candidate's exact full shard-integrity check passed
on Windows X64: 1,421 shards, zero offenders, exit 0; wall 479.095 s.
The earlier incomplete archive run was cancelled because it lacked the
host helper. The actual measured checkout pin is f68bb26f1d77, and the
checker/helper are unchanged through 2dfcaeb648d9. The closure evidence
guard on the original retirement commit passed with zero fixed/closed
transitions (administrative obsolete closure).

The [paired performance report](../../../08_tracking/bug/windows_bug_shard_owner_check_perf_2026_12_07.md)
contains the exact measurement. #1153's measurement criterion is satisfied
in the candidate; the linked bug's performance obligation remains open.
No physical deletion, runtime release test or performance qualification
is claimed. Counts are candidates until landing.
The repository TODO writer claimed and completed #1153 with the measurement
note; its candidate status is closed. Validation preserved all 951 valid
TODO IDs, changed only #1153 open -> closed, and verified the new XXH3 seal.
Against the pinned 8ac7f4678e47 baseline, the combined candidate now has
428 unresolved TODOs and 925 unresolved bugs (1,353 total). This is not
a live release count until the candidate is integrated.

## Reconciliation after merged checker repair — f0c7a985ec83

[PR #16197](https://github.com/ormastes/simple/pull/16197) merged the
Windows closure-evidence fixture-cost repair at `f0c7a985ec83`.
The exact repair candidate passed all 16 local mandatory push gates;
cold 1848.923 s, warm 314.946 s, invalid-range negative exit 2.
The normal TODO writer records #985 completed against that merged PR
and #1153 completed against the Windows full-shard measurement.
Both rows were rebuilt from the fresh upstream TODO DB, preserving
all unrelated concurrent changes and the 951 valid IDs. The new
XXH3 seal was independently checked. One obsolete bug shard remains
the only bug tracker change in this candidate, with no ID deletion.

The [current candidate register](unresolved_todo_bug_register_candidate_2026-12-11.sdn)
uses the full canonical merged bug overlay and the fresh TODO database.
Upstream normalized many legacy lifecycle spellings; notably
`verification_pending` remains unresolved, just as the historic
`fix-implemented-verification-pending` does. No normalization is counted
as a successful closure.

| Queue | TODO | Bug |
|---|---:|---:|
| Existing work | 32 | 9 |
| Closure review | 0 | 2 |
| Open triage | 87 | 244 |
| Host-specific | 52 | 0 |
| Verification | 0 | 664 |
| Blocked/deferred | 254 | 13 |
| Total unresolved | 425 | 932 |

Pinned upstream base: 427 TODOs and 933 bugs unresolved. Candidate:
425 TODOs and 932 bugs, 1,357 total. Candidate delta is exactly two
completed TODOs and one obsolete bug; linked Windows performance bug
remains open. The 52 remaining host links are unique (47 open bugs,
5 verification_pending). The register preserves historical claim state,
not assumed current owner liveness. No release-product test or release
admission is claimed. The counts are candidate-pinned, not a claim that
the continuously advancing branch has merged the tracker transitions.

## Current upstream seal integrity repair

The full candidate shard check on `a112efdc1a73` inspected 2,197 shards
and failed after 591.628 s with exactly two unsealed upstream records:
`native_build_cold_source_load_transitive_interface_type_unresolved_2026_12_11`
and `native_build_file_worker_second_owner_exit1_empty_stderr_2026_12_11`.
The committed base `f0c7a985ec83` and refreshed upstream
`cf691586fc91` both contain these exact row files without seals.
The normal repository reseal tool passed its eight fixtures and generated
the two missing XXH3 sidecars. Neither SDN file nor any claim/status
was changed. Preserve their original ownership and unresolved criteria.
The first failed full check remains a failure; the corrected candidate
requires its own integrity check.

## Final rebase reconciliation — c193bd012441

The corrected candidate at the prior pin passed the complete shard
integrity check: 2,197 shards, zero offenders, exit 0, 438.956 s.
The next upstream base `c193bd012441ac200912998642e856907cc27a8f`
closed unrelated TODO #1138, preserved with both original claim rows.
The rebase combined these with our two exact status transitions and
four claim rows, and resealed the combined TODO DB. The previously
passed reseal fixtures were not repeated on identical checker inputs.

Upstream changed only two bug shards between the previous and this
pin. Their current owner identities and seals, and the two restored
seals, passed direct incremental verification; canonical merged output
contains unique valid IDs. The parser-pattern bug moved to
`verification_pending`, not terminal. The updated candidate register
supersedes the preceding f0c7 count and records **424 TODOs + 932 bugs
= 1,356 unresolved** (upstream base 426 + 933). Only our two TODO
completions and one obsolete bug account for the candidate reduction.
No other status, row, or owner was changed by our transition.

Upstream also integrated a later host-facade portability refinement to
the merged fixture cache (commit f79f9be91c4d). Its changed source
identity requires the ordinary cold fixture path if the exact current
key is not available. The actual close-evidence range scan remains
mandatory; no prior marker is treated as proof for different bytes.

### Follow-up: Windows LLVM activation (TODO #1154)

On the Windows x86-64 host, both host-local activation scripts originally
selected MSVC-target `clang`. The corrected scripts now select GNU/UCRT
clang first and keep LLVM 23.1.1 library discovery intact. Separate PowerShell
and Git Bash checks passed for bare clang, both architecture-specific
GNU drivers, library presence and repeat activation. See the dated evidence in
`doc/08_tracking/bug/windows_llvm_activation_msvc_clang_shadows_llvm_mingw_i686_2026-11-22.md`.
Close only the host TODO; the linked bug remains open and the historical
candidate register is unchanged. No compiler bootstrap or product qualification
was performed for this follow-up.

### Follow-up: Windows bounded capture (TODO #1151)

The explicit seed instrumentation completed on Windows: raw, observed and
MCP context finite over-cap producers returned retained output with the
correct truncation flag/counter. The original unchanged spec had no verdict
because its test harness rejected `@representation_boundary` before
execution. Close only #1151; preserve the linked open bug and compatible
admitted-runner requirement. Evidence:
`doc/08_tracking/bug/2026-11-15_ctx_capture_truncation_windows_bounded_run_timeout.md`.

## 2026-12-12 actual merged register refresh

Current decision pin: `4e279854156869d616c8e95d06c645dcdb1b931a`.
The historical candidate register remains immutable. The new
[`unresolved_todo_bug_register_current_2026-12-12.sdn`](unresolved_todo_bug_register_current_2026-12-12.sdn)
records the **1,351** currently unresolved IDs exactly once (419 TODOs and
932 bugs), using the canonical owner-shard merged view and valid TODO rows.
It is an actual branch snapshot, not a working-session ownership claim.

| Queue | TODO | Bug | Current routing |
|---|---:|---:|---|
| 1. Already owned | 32 | 9 | Keep owner, review latest claims/PR before resuming |
| 2. Review closure/supersession | 0 | 2 | Original acceptance still needs admitted runner |
| 3. Open triage | 83 | 240 | Inspect remaining criterion; do not duplicate owner work |
| 4. Host follow-up | 50 | 0 | Use exact linked bug and artifact/platform |
| 5. Verification | 0 | 668 | 92 `fix-implemented-verification-pending`, 576 `verification_pending` |
| 6. Blocked/deferred | 254 | 13 | 254 TODOs; 12 blocked bugs and 1 deferred bug |

Literal open totals: 135 TODOs and 247 bugs (382). There are 30 in-progress
TODOs and 4 fixing bugs; queue 1 additionally retains explicitly owned open
records. P0 remains five TODOs (two in progress, three blocked) and seven
verification-pending bugs. No release exception or product qualification is
implied by the register.

### Changes since the merged candidate

- Five TODO closures: #1124 and #1125 (PR #16208), #1141 (PR #16207),
  #1154 (PR #16206), #1151 (PR #16212).
- Three bugs move from open to `verification_pending`, with individual
  done claims: `for_loop_struct_copy_per_iteration_alloc_2026-11-05`,
  `seed_option_equality_unwraps_inconsistently_2026-12-09` (PR #16207),
  `BUG-NATIVE-F32-INTERP-WIDENED-DIGITS-20261209` (PR #16208). These are
  *not* terminal closures. Move them to verification, not fresh implementation.
- No added or newly reopened unresolved ID, no physical removals, and no
  further bug closure in this interval. Astra did not find another defensible
  obsolete/duplicate closure in its additional review.
- The `windows_bug_shard_owner_check_perf_2026_12_07` improvement (PR #16209)
  remains open for controlled measurement; the new native batch sample was
  164 s vs 276 s on 2,197 unchanged shards and the full check passed in 235 s.

### Tracker shape follow-up (existing maintenance owner, TODO #952)

The merged-view refresh exposed 16 three-field, line-number-bearing prose
rows under `bug_fix_claims` across 12 owning shards. They are not claims.
All 12 owning bug IDs are terminal; the separate `claim_shape_review` table
lists them and their last structurally valid historical claim. Direct source
inspection confirmed all 16 rows follow the claim header without a subsequent
section header in their owning shards (some follow a blank line). Do not
interpret a line number or a historical fixing state as an active assignment.
The maintenance owner should reconcile the original prose into the intended
investigation/strategy table, preserve exact contents and any remaining history,
and validate owner seals plus merged row shape. No tracker row was changed by
this audit and no new implementation assignment was made for the terminal IDs.

Two terminal TODO rows (#1123, #1125) contain unescaped inner quotes in
prose and do not split to the expected field count with the CSV-style reader.
Their fixed ID/priority prefix and `closed, true` suffix were independently
checked; neither enters the unresolved register. Refer the prose encoding
caveat to #952 rather than editing concurrent tracker history here.

Evidence: canonical `bug-db-shard.shs merged` exited zero on the pinned
checkout. A separate fixed-field extraction verified equality of the entire
unresolved `(tracker, ID, priority, status)` set, uniqueness, and queue/status
consistency against the new SDN artifact (1,351/1,351). A separate owner-shard
read confirmed the 16 claim-shape rows. This was a read-only refresh, not a
rerun of previously green release-product or full owner checks.
Astra independently compared the old and new registers: only the five named
TODO IDs leave the set; only the three named bugs change queue; the 12
terminal claim-shape IDs create no assignments. No review blocker found.

### P1 triage follow-up at `f1f140c9d10f`

- `windows_redirected_stack_marker_inheritance_2026_12_01`: implemented
  source fix and exact three-case spec still present; historical live 3/3 is
  report evidence only. Move from open triage to `verification_pending`
  with the current source-matched admitted Windows runner criterion and
  a `waiting_verify` claim. Historical stack-overflow causality remains a
  separate unknown. No terminal count reduction; Astra concurs.
- `prepush_hook_unpassable_native_build_oom_2026-08-17`: normal work-branch
  push evidence refutes the old universal push-blocking description. The
  old native gate still exists but is not named in mandatory wiring; do not
  infer native-build verification or obsolete retirement from that fact.
  Keep open under native-build/guard-wiring acceptance. Both reports were
  updated with the remaining exact criteria; the earlier pinned register
  is preserved as historical evidence.
Candidate owner-shard check: `bug-db-shard.shs check` exit 0, 2,197 shards, 0 offenders, merged IDs unique.

### P1 wide-integer triage follow-up at `b6a72529fbe9`

`jit_array_element_i64_storage_truncation_2026-08-17` moves from open triage
to verification pending. Exact original numeric roundtrip passed in both
interpreter and strict JIT on the identified Windows seed; the unchanged
19-line parity fixture is byte-identical across both modes. Both named
SSpecs still require a compatible admitted runner; the linked root wide-int
record retains its distinct LLVM AOT gate. Do not count two independent
implementation fixes or two terminal closures. Astra concurs; no source
implementation changed.
Candidate owner-shard check: exit 0, 2,197 shards, zero offenders.

### P1 class receiver follow-up at `0c073209d544`

The Windows seed interpreter preserved an array append through a deeply
nested class receiver and exposed it through an existing alias. This
addresses the direct diagnostic for the previously unbuilt
`projections_live` hunk in
`jit_class_mutation_drop_characterization_2026-07-04`. Route the record to
verification pending with its source-matched self-hosted and system checks
still due. Astra confirmed the canonical row had no active claim.

### Windows link artifact follow-up at `b7f50bf6430d`

TODO #1155 completed on the frozen Windows GNU Phase 2 capsule. Both the
runtime archive and linked AMD64 executable defined all 11 names listed as
excluded by the static Windows census. The current hosted Rust definitions
sit outside the census's Rust search path. The linked P3 report records
artifact digests and retains the current release and guard requirements.

## Release work queue at dcaa10c7bb

The [merged release work queue](unresolved_todo_bug_register_dcaa10c7bb.sdn)
lists all 1,359 valid unresolved records at `dcaa10c7bb`. The canonical TODO
database contributes 421 records (147 open, 17 in progress and 257 blocked).
The merged bug database contributes 938 records (254 open, 672 awaiting
verification, and 12 blocked or deferred). The verification queue includes the
one `wait-verify` record.

Each row preserves the tracker status and the most recent recognized claim
event, when available. Queue assignments retain prior explicit open ownership
and closure review routing where the record still qualifies. Check current
tracker claims before starting work from this release snapshot.

## Release work queue at e39f419c20

The [updated release register](unresolved_todo_bug_register_e39f419c20.sdn)
contains 1,316 valid unresolved records from the merged release revision.
The 877 bugs include 221 open (8 P1, 65 P2 and 148 P3), 645 awaiting
verification, 10 blocked and one deferred. The 439 TODOs include 156 open,
17 in progress, two awaiting verification, 263 blocked and one deferred.

The register preserves queue routing and claim history. Consult the current
tracker before starting work. A linked bug can be fixed while its TODO still
has separate acceptance criteria.

## Plan 7 Reconciliation — Phase 3 Tool Bug-Fix and Verification Closure (2026-12-14)

- **Plan document:** [plan7_phase3_tool_bugfix_verification_closure_2026-12-14.md](plan7_phase3_tool_bugfix_verification_closure_2026-12-14.md)
- **Refreshed baseline (`release/1.0.0` @ `6e511674a830`):** `+26` commits over the `ea91105e8c77` audit snapshot (`228 open`, `10 blocked`, `627 verification_pending` incl. `2 fix-implemented-verification-pending`, `1 deferred`; `Open bugs: 228 without active TODO: 0`; TODO DB `1,185` total = `552 closed`, `350 open`, `264 blocked`, `16 in_progress`, `2 verification_pending`, `1 deferred`).
- **Execution model:** Source-matched admitted Phase 3 self-hosted compiler (`Gate P3-0`, coordinating with `TODO 1235`), isolated per-tool executable/carrier qualification (`Gate P3-1` / `P3-2`), and §9 v2 tracking closure (`classification` + `acceptance` + `acceptance_receipts` + CU-015 `close_evidence` pairs), reserving Phase 4 (`TODO 1238`, `1223`, `1445`) strictly for final umbrella CLI assembly, release matrix, and full-workload budgets.
- **Lane partition:**
  - Active (`L0`–`L7`, `L9`): SCV, Build Runner, Simple Container, Simple Orchestrator, Caret Suite, Simple Compiler, Interpreter, Test Runner, and Tracking/Closure QA.
  - Excluded (`L8` — Simple Browser): Owned concurrently by another agent (PR `#17148`, `work/browser-vulkan-beauty-agent-cli-plan-20261214`).
- **Progress log:**
  - `2026-12-14` Wave 0 initialized on `release/1.0.0 @ 6e511674a830` (`work/p3-tool-closure-w0-plan7-20261214`); canonical counts refreshed and Gate `P3-0` compiler admission started.

## Plan 8 Reconciliation — Compiler & Interpreter Verification Completion (2026-12-14)

- **Plan document:** [plan8_compiler_interpreter_verification_completion_2026-12-14.md](plan8_compiler_interpreter_verification_completion_2026-12-14.md)
- **Carbon Review & Replan:** [plan8_compiler_interpreter_verification_carbon_review_replan_2026-12-14.md](plan8_compiler_interpreter_verification_carbon_review_replan_2026-12-14.md)
- **M0 Inventory:** [plan8_verification_inventory_2026-12-14.sdn](plan8_verification_inventory_2026-12-14.sdn)
- **Synchronized Baseline (`release/1.0.0` @ `87a02954c012`):** `228 open`, `10 blocked`, `627 verification_pending` (`1 Important`, `7 P0`, `179 P1`, `319 P2`, `119 P3` + `2` `fix-implemented-verification-pending`), `1 deferred`, `2,645 closed`.
- **Execution Architecture:** Dual-lane P3 native (`build/rc-qualified/rc75` `native-build`) + explicitly labeled P1 diagnostic SSpec runner (`build/plan6-seed-target/release/simple.exe`), live `Lean 4.30.0` / `Lake 5.0.0` proofs across the 44 existing `src/verification/*` packages (`#print axioms`, `0 sorryAx`), finite `spec/tla/` protocol models + `TlaActionMappingV1` trace replays (with truthful `ToolUnavailable` where JVM/TLC is absent), and FV2 `ScenarioPropertyRegistryV1` bindings across Waves `P8-W0`–`P8-W7`.
- **Progress log:**
  - `2026-12-14` Wave 0 (`P8-W0`) initialized in isolated worktree `C:\dev\wt\plan8-verification-20261214` (`work/plan8-w0-carbon-plan-inventory-20261214`); Plan 8, Carbon Replan, Architecture, Detail Design, System Test Plan, Agent Tasks, and M0 Inventory SDN authored.
  - `2026-12-14` Waves `P8-W0`–`P8-W6` merged (`#17185`, `#17201`, `#17227`, `#17235`, `#17240`, `#17243`, `#17248`) and Wave `P8-W7` finalized: `plan8_verification_inventory_2026-12-14.sdn` bound to actual specs/PRs, `owned_lease_short_view_static_contract_gap_2026-10-21.md` and `rc76_borrowed_slice_len_bootstrap_compat_2026-12-13.md` annotated with `2026-12-14` receipts (preserving open boundaries and `rc.76` shims), and full completion report recorded in [compiler_interpreter_verification_completion_2026-12-14.md](../../../09_report/compiler_interpreter_verification_completion_2026-12-14.md); `P4-artifact-pending` (`rc.71` stale) and live JVM TLC (`ToolUnavailable` exit `2`) remain explicitly open.

## SimpleOS Completion & Performance Qualification Reconciliation (2026-12-14)

- **Plan document:** [simpleos_completion_design_perf_qual_plan_2026-12-14.md](simpleos_completion_design_perf_qual_plan_2026-12-14.md)
- **Carbon Review & Replan:** [simpleos_completion_design_perf_qual_carbon_review_replan_2026-12-14.md](simpleos_completion_design_perf_qual_carbon_review_replan_2026-12-14.md)
- **M0 Inventory:** [simpleos_completion_inventory_2026-12-14.sdn](simpleos_completion_inventory_2026-12-14.sdn)
- **Synchronized Baseline (`release/1.0.0` @ `3e5ba646867b`):** +218 commits over draft snapshot `7fdca2b42f13`, re-anchored on `thor` (`aarch64` host: `x86_64` QEMU under TCG, headless TTY, no host Vulkan ICD / QEMU 8.2.2 Venus) across Waves `SOC-W0`–`SOC-W7`.
- **Progress log:**
  - `2026-12-14` Wave `SOC-W0` initialized in isolated worktree `/home/yoon/dev/simple-wt-simpleos-carbon-20261214` (`work/simpleos-c-w0-carbon-plan-20261214`); Saved Plan, Carbon Replan, Research, Requirements/NFRs, Architecture, GUI/TUI/Detail Design, System Test Plan, Agent Tasks, and M0 Inventory SDN authored.

## Plan 9 Reconciliation — Unclassified Records Classification (2026-12-15)

- **Plan document:** [plan9_unclassified_records_classify_route_resolve_2026-12-15.md](plan9_unclassified_records_classify_route_resolve_2026-12-15.md)
- **Classification ledger:** [plan9_unclassified_records_classification_2026-12-15.sdn](plan9_unclassified_records_classification_2026-12-15.sdn)
- **Synchronized baseline (`release/1.0.0` @ `4fb0734c2c7acd`):** all 342 previously unclassified records (311 bugs + 31 TODOs) verified unchanged in state and classified via U0–U4 into v2 side tables (310 bug shards resealed; 31 TODO classifications + 25 selectors written), with 1 `valid=false` bug held for owner review and 6 active `fixing` claims preserved.
- **Next gate:** receiving leads claim by tracker ID from the ledger and run original acceptance on admitted artifacts; no records were closed by triage.

## Plan 10 Reconciliation — Windows Native & Host-Anchored GPU/Vulkan Resolution (2026-12-15)

- **Plan document:** [plan10_windows_native_and_vulkan_resolution_2026-12-15.md](plan10_windows_native_and_vulkan_resolution_2026-12-15.md)
- **Host Replan:** [plan10_windows_native_host_replan_2026-12-15.md](plan10_windows_native_host_replan_2026-12-15.md)
- **Machine Inventory:** [plan10_windows_native_inventory_2026-12-15.sdn](plan10_windows_native_inventory_2026-12-15.sdn)
- **Synchronized baseline (`release/1.0.0` @ `d76bcb30f138`):** 41 records (`26 bugs + 15 todos`) re-anchored from the prior AMD Vulkan Windows plan onto the actual `windows-x86_64` host (`NVIDIA GeForce GT 705` Fermi `GF119`, `0` Vulkan ICDs, `2560x1440@60Hz` display, `llvm-mingw-20260922-ucrt` + VS 2022 + `rc.75` P3 MSVC / `rc.71` P4 MSVC / `plan6` P1 seed) across Waves `P10-W0`–`P10-W5`.
- **Progress log:**
  - `2026-12-15` Wave `P10-W0` initialized in isolated worktree `C:\dev\wt\plan10-win-vulkan-20261215` (`work/plan10-w0-host-replan-20261215`); saved Plan 10, Host Replan, sealed SDN inventory, U0–U4 v2 classifications/selectors (zero closures), and SPipe inventory spec + manual.

## Plan 11 Reconciliation — Unresolved Tracking DB Categorization (2026-12-15)

- **Plan document:** [plan11_unresolved_db_categorization_2026-12-15.md](plan11_unresolved_db_categorization_2026-12-15.md)
- **Classification ledger:** [plan11_unresolved_db_categorization_2026-12-15.sdn](plan11_unresolved_db_categorization_2026-12-15.sdn)
- **System test:** `test/03_system/app/tracking/feature/tracking_db_categorization_spec.spl`
- **Synchronized baseline (`release/1.0.0` @ `6598a4f3330`):** 340 unresolved P0/P1 records (126 bugs, 138 TODOs, 75 features, 1 task) categorized via 7 parallel domain lanes and applied through `simple tracking classify --batch` (actively claimed records held untouched).
- **Wave 2 (P2/P3):** [plan11_wave2_p2_p3_db_categorization_2026-12-15.md](plan11_wave2_p2_p3_db_categorization_2026-12-15.md) and [ledger](plan11_wave2_p2_p3_db_categorization_2026-12-15.sdn) — 792 unresolved P2/P3 records (356 bugs, 391 TODOs, 45 features) categorized via 15 parallel domain lanes plus a rebase delta lane at `bf3aa2cbfce` (671 applied, 121 held by active claims).
- **Wave 3 (new & released-claim delta):** [plan11_wave3_db_categorization_2026-12-16.md](plan11_wave3_db_categorization_2026-12-16.md) and [ledger](plan11_wave3_db_categorization_2026-12-16.sdn) — 41 newly filed or newly unclaimed unresolved records (38 bugs, 2 TODOs, 1 feature) categorized via 3 parallel domain lanes at `56fa03ea1f8` (26 applied, 15 held by active claims).
- **Wave 4 (native-build/HIR & Option-arg delta):** [plan11_wave4_db_categorization_2026-12-16.md](plan11_wave4_db_categorization_2026-12-16.md) and [ledger](plan11_wave4_db_categorization_2026-12-16.sdn) — 9 newly filed or newly unclaimed bug records categorized via 2 parallel domain lanes at `ccd50ad2133` (5 applied, 4 held by active claims); `tracking_db_categorization_spec.spl` given its `# @cover` header for system-test admission. Together, Waves 1–4 categorize 1,182 records.

## Plan 12 Reconciliation — GH RC + Bootstrap Phase 5, P5 Apps/Tools & Linux/QEMU Closure (2026-12-16)

- **Plan document:** [plan12_p5_app_linux_qemu_bug_todo_closure_2026-12-16.md](plan12_p5_app_linux_qemu_bug_todo_closure_2026-12-16.md)
- **Carbon Review & Replan:** [plan12_p5_app_linux_qemu_carbon_review_replan_2026-12-16.md](plan12_p5_app_linux_qemu_carbon_review_replan_2026-12-16.md)
- **97-Record Inventory:** [plan12_p5_app_linux_qemu_inventory_2026-12-16.sdn](plan12_p5_app_linux_qemu_inventory_2026-12-16.sdn)
- **Synchronized Baseline (`release/1.0.0` @ `515b8bb723b`):** Admitted SHA-256-verified GitHub RC `rc-1.0.0-rc.74` (`linux-aarch64` Phase-3b `simple-runtime` `sha256: ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`), paired with read-only Stage-2 `97f762a` and `qemu-system-{aarch64,x86_64}` across `P5-S0` (Bootstrap P5), `P5-S1` (P5 Essential Apps), `P5-S2` (P5 Essential Tools), `P5-S3` (Standalone Apps), `P5-S4` (Web/UI CPU), and `P5-S5` (QEMU App/WM/Baremetal) in Waves `P5A-W0`–`P5A-W4`.
- **Progress log:**
  - `2026-12-16` Wave `P5A-W0` initialized in isolated worktree `/home/yoon/dev/simple-wt-p5-app-closure-20261216` (`work/p5-app-w0-carbon-plan-20261216`); GH RC `rc.74` downloaded, SHA-256 verified, and Hello native-build `PASS` (`rc=0`); Plan 12, Carbon Replan, 97-record SDN inventory, SPipe docs, and `p5_app_linux_qemu_inventory_spec.spl` + manual authored.
