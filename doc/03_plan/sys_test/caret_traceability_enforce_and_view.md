# System Test Plan: Caret Traceability Enforcement & View (SPipe)

**Date:** 2026-12-05
**Status:** Design Proposed
**Baseline Branch:** `release/1.0.0` (`f289027dc`)
**Authority:** [caret_suite_traceability_proposal_2026-12-05.md](../../04_architecture/caret_suite_traceability_proposal_2026-12-05.md) §9
**Detail Designs:**
- [traceability_enforcement_v2.md](../../05_design/infra/traceability_enforcement_v2.md)
- [caret_traceability_view_v2.md](../../05_design/app/llm_caret/caret_traceability_view_v2.md)
**Carbon Task Plan:** [caret_traceability_enforce_and_view_carbon.md](../agent_tasks/caret_traceability_enforce_and_view_carbon.md)

---

## 1. Test Suites & Generated Manuals

| Spec File (Executable `.spl`) | Mirrored Generated Manual (`.md` ONLY) | Scope |
|---|---|---|
| `test/03_system/app/llm_caret/feature/caret_traceability_view_spec.spl` | `doc/06_spec/03_system/app/llm_caret/feature/caret_traceability_view_spec.md` | Caret GUI/TUI/Slop/CLI/MCP parity, navigation, MDSOC overlays, coverage denominators, stale/capture states, pilot `queue_ctrl` UI flows |
| `test/03_system/app/traceability/feature/traceability_enforcement_spec.spl` | `doc/06_spec/03_system/app/traceability/feature/traceability_enforcement_spec.md` | `spipe artifact ensure`, SCV/CI/`merge_group` enforcement, PDF/manual round-trip, formal writer coverage (`TRACE-FORMAL`), warm-build budget, incremental == full audit |

**SPipe Quality Rules (Mandatory):**
- Built-in matchers only: `to_equal`, `to_be`, `to_be_nil`, `to_contain`, `to_start_with`, `to_end_with`, `to_be_greater_than`, `to_be_less_than`.
- **Zero** `pass_todo`, **zero** `expect(true).to_equal(true)`, **zero** empty test bodies.
- Unimplemented shared setup/checker helpers fail immediately via `fail("...")`.
- **Zero** `*_spec.spl` files under `doc/06_spec/`.

---

## 2. Pilot Vertical Slice Journey (`queue_ctrl` FSM)

1. Select `REQ-QUEUE-0042` (Reset returns queue to idle) in Caret `Trace` tab.
2. Navigate upstream to Draft `D1`, Research `R1`, and external clause provenance; open executable Acceptance SSpec `S1` & `S2` and mirrored manual anchor.
3. Inspect Integration public-surface contract coverage and RTL/unit state coverage (`4/4` values, `1/3` states, `4/12` state×command pairs when tested only in `Idle`).
4. Introduce a new state writer `QueueCtrl.force_abort_reset` missing its required invariant check.
5. Verify:
   - Caret Evidence & `TRACE-FORMAL` name `QueueCtrl.force_abort_reset` with exact `file:line`.
   - `simple trace audit` / CI gate rejects verification even if existing functional tests pass.
   - Fixing the writer clears `TRACE-FORMAL` and passes pilot qualification.
   - An unrelated warm `.spl` build records `0` added processes and `0` documentation reads.

---

## 3. Acceptance SSpec Matrix (13 Proposal §9 Journeys)

| # | Journey | Spec & Step Helper | Required Assertions & Evidence Type |
|---|---|---|---|
| J01 | Draft splits after research; feature path moves | `traceability_enforcement_spec.spl` | Both new REQs retain `D1` intent & `R1` finding; old links resolve via `aliases`. (`sdn`, `exec`) |
| J02 | Two agents race for same artifact; third invents filename | `traceability_enforcement_spec.spl` | Retries return 1 owner; SCV & CI emit `TRACE-PATH` / `TRACE-ID` pointing to existing owner. (`sdn`, `exec`) |
| J03 | Registered file deleted or renamed while consumer is unchanged | `traceability_enforcement_spec.spl` and `trace-enforce-gate.shs --selftest` | A dangling declaration emits `TRACE-REF` on the exact PR or merge-group candidate. A candidate containing the repaired reference passes. Capture both the local fixture and hosted CI verdicts. (`exec`, `log`) |
| J04 | PDF clause -> SSpec scaffold & generated manual | `traceability_enforcement_spec.spl` | Clause digest/page/strength bound; manual opens at `#anchor`; behavioral acceptance remains pending until real oracle passes (`grants_acceptance_credit == false`). (`artifact`, `sdn`) |
| J05 | Public API gains error path on one backend | `caret_traceability_view_spec.spl` | Target denominator increments (`+1`) on that backend only; other backends unchanged; happy-path run shows 1 visible missing contract. (`sdn`, `tui`) |
| J06 | SSpec passes while instrumentation disabled; partial page | `caret_traceability_view_spec.spl` | Acceptance = `PASS`; MDSOC hits = `Not collected`; partial page displays explicit cursor & `Partial`. (`tui`, `gui`) |
| J07 | Two features share an executed canonical module | `caret_traceability_view_spec.spl` | Both Feature×Layer cells link canonical `module_id`; aggregate `unique_executed_ids` counts it **once**. (`sdn`, `gui`) |
| J08 | VHDL run exercises every command only in `Idle` | `caret_traceability_view_spec.spl` | Caret displays `4/4` values, `1/3` states, `4/12` state×command pairs; separate `reduced_domain_note` isolation verified. (`sdn`, `tui`) |
| J09 | New reset writer bypasses generated invariant | `traceability_enforcement_spec.spl` | Analytic check flags exact writer symbol even when functional tests pass; `model_checked`, `theorem_proved`, `assertion_emitted`, `assertion_exercised` keep distinct statuses. (`exec`, `sdn`) |
| J10 | Old passing run arrives after switching agent/revision | `caret_traceability_view_spec.spl` | Active Caret selection & `snapshot_id` remain unchanged; late run appears only under its own attempt history. (`tui`, `gui`) |
| J11 | Counterexample reproduces a closed bug | `caret_traceability_view_spec.spl` | BugDB + `DefectLifecycleLedgerV1` shows prior `fix_revision`, reopened flag, `recurrence_count + 1`, and affected AC link. (`sdn`, `gui`) |
| J12 | Trace index missing, stale, or corrupt | `traceability_enforcement_spec.spl` | Preview renders `Incomplete` / last valid generation banner; mandatory CI exits `2`; cold rebuild == incremental graph. (`exec`, `log`) |
| J13 | Developer runs an unrelated warm build | `traceability_enforcement_spec.spl` and a production warm-build run | Assert `0` added processes and `0` doc reads from real process and I/O measurements. Time SCV capture separately from compiler and linker work. The synthetic Git harness reports shell-gate elapsed time and document reads. (`log`, `sdn`) |

The J03 shell fixture builds two independently passing Git branches. One adds
a declaration and the other renames its target. Their combined candidate fails
with `TRACE-REF` until the declaration is repaired. Separate assertions cover
staged and worktree deletions.

The hosted J03 negative control deleted only
`doc/08_tracking/trace/features/queue_ctrl_pilot.sdn` and retained its reference
in `config/traceability/namespaces.sdn`. GitHub ran
`sh scripts/check/trace-enforce-gate.shs --github-event` on the `pull_request`
merge `b973f2f07427cb26b27ee3ec917d919da8464136`, with base
`313a25ede67b75781995b9f66cf900d0af60995a` and head
`cb4dbb2c26831944e5b709ec205afadc3520555f`. The required gate exited `1` with
`TRACE-REF` and rule `R-DANGLING-REF`, naming the deleted declaration and the
remaining namespace reference. The control closed without merging, and its
temporary branch was deleted.
[PR #19145](https://github.com/ormastes/simple/pull/19145) ·
[Required Gates job](https://github.com/ormastes/simple/actions/runs/50754705689/job/156619444293)

The retained receipt SHA-256 is
`7a588a97d9b03657c73001110ffeed64aa43402bfbeebb8cbd907e276e140a3c`.
The raw job log SHA-256 is
`d574c97af57d0bf3f57946168666fc1505b56647f99e7bf22ee7e0dbe237521d`.

The hosted stale-SSpec control gave the normally passing synthetic receipt
fixture a preceding source commit with the same tree and recomputed the
receipt digest. GitHub checked `pull_request` merge
`2edf39b74fdeb02838c39eec1be22cd7dd7a4952` from base
`4fba817cca6f0374e390763dd50942b5326ad86a` and head
`3a6aa8ef80783320590dd1ad8f428a9cdc22abf5`. The gate exited `1` with 56 of 57
selected tests passing. The sole failure was `SSpec field source_commit mismatch`.
The retained receipt SHA-256 is
`6596e0be1a52a1c4bc893b3d8cd11ab3e45adf86a78106a4fe7ab64e181e7672` and the
raw job log SHA-256 is
`c5e462ad396222ff2149a99c03c37efdd4add55d1c2d1441ec4d3db3662443b7`.
[PR #19174](https://github.com/ormastes/simple/pull/19174) ·
[Required Gates job](https://github.com/ormastes/simple/actions/runs/50765984931/job/156656703742)

The earlier hosted zero-execution control deliberately let the verifier
accept zero executed and passed counts. A hash-matching synthetic receipt
with no executions made the refusal test fail with `Missing expected exception.`
on `pull_request` merge `345155d3452bc3eff64162d42558f443e787001a`, from base
`574d15edac0caddc2a44c1372583cbad6e1fec18` and head
`7dff4d1624d35c0476dbde6192d58792ac31a0e3`. The gate exited `1` with 27 of 28
selected tests passing. The retained receipt SHA-256 is
`fa7d788e17d94de0a46623f859b979c2cb0222d0321c9320511d931509e756c7` and the
raw job log SHA-256 is
`30a02562c53b349c1d68c4d7a87a3349899c174243d4b91e33d72a415353e452`.
[PR #18990](https://github.com/ormastes/simple/pull/18990) ·
[Required Gates job](https://github.com/ormastes/simple/actions/runs/50691356245/job/156419140198)

Both controls used synthetic inputs in hosted PR runs. Both PRs closed
without merging.
Hosted `merge_group` and qualified SCV/SSpec execution receipts remain pending.

For J09, the SSpec fixture checks verdict classification from supplied evidence.
Source-bound Lean or TLC output and the emitted and exercised assertion
require separate artifacts from the actual toolchain.

---

## 4. Evidence Capture & Sign-off Checklist

- [ ] TUI screen captures under `build/test-artifacts/test/03_system/app/llm_caret/feature/caret_traceability_view_spec/`
- [ ] GUI screenshots / goldens under `doc/06_spec/image/test/03_system/app/llm_caret/feature/caret_traceability_view_spec/`
- [ ] Generated manuals (`doc/06_spec/03_system/...`) regenerated and readable standalone without opening `.spl` source specs
- [ ] `find doc/06_spec -name '*_spec.spl' | wc -l` == `0`
- [ ] Highest-capability reviewer sign-off on all 13 journeys + warm-build benchmark receipts
