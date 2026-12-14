# Agent Task Breakdown — Simple Developer Server

**Date:** 2026-12-09
**Target Branch:** `release/1.0.0`
**Sidecar Lanes:** `N/A` (single high-capability Carbon implementation lane with independent `research` PR diff reviewer)
**Merge Owner:** Primary execution session (`work/simple-developer-server-carbon-20261209`)
**Final Reviewer:** Independent `Carbon Architecture & PR Reviewer` subagent (`P0=0`, `P1=0` required before PR merge)

| Task | Owner | Deliverable |
|---|---|---|
| T1 | Primary Lane | Sync `release/1.0.0`, author Carbon replan, SPipe research/requirements/arch/design/guide, SDN policy, and lockstep 26-tool catalog updates |
| T2 | Primary Lane | Implement `src/app/dev_server/*.spl` (10 modules covering §1–§14 and Milestones 1–8) |
| T3 | Primary Lane | Implement unit/integration/system SPipe specs + mirrored `doc/06_spec/` manuals with exact `Source SHA-256` |
| T4 | Primary Lane + Native Stage-2 | Score SSpecs via `sspec-score-seed-lane.shs`, compile & execute Stage-2 native binary + live loopback HTTP `--serve` qualification + negative probe |
| T5 | Independent Subagent + Primary | Full `git diff` review (`P0=0`, `P1=0`), Carbon pack/audit checks, push `work/*`, PR review & admin merge onto `release/1.0.0` |
