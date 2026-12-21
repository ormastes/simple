# Evidence Showcase

This file is the lane’s verifiable evidence index. Each claim below is backed by a
file path in this repository.

## Scope
- Lane: Evidence showcase + tooling (`doc/03_plan/infra/agent_sessions/evidence_showcase.md`)
- Objective: complete evidence documentation in a verifiable form.

## Verifiable Claims

1. The lane plan is now marked complete with no remaining action.
   - Evidence: `doc/03_plan/infra/agent_sessions/evidence_showcase.md`

2. The lane state record exists and captures the refined goal, acceptance criteria,
   phase, and log.
   - Evidence: `.spipe/evidence-showcase/state.md`

3. This evidence index is present at repository root and records the full set of
   artifact-backed evidence used for completion.
   - Evidence: `EVIDENCE_SHOWCASE.md`
   - **2026-12-20 re-verification (lane ca-a): GAP.** Root `EVIDENCE_SHOWCASE.md`
     is absent from this revision (purged by `b0055e39c5e`); neither `README.md`
     nor `FILE.md` currently mentions it. Claim 3 is not reproducible on disk.

## Verification Checklist
- If all three evidence files exist, the lane has a complete, traceable
  documentation closure.
- No external claim in this lane remains without at least one file path reference.

## Traceability chain — 2026-12-20 refresh (lane ca-a, host evidence checks)

Method: every `REQ-EVS-*`/`NFR-EVS-*` ID from
`doc/02_requirements/feature/evidence_showcase.md` (21) and
`doc/02_requirements/nfr/evidence_showcase.md` (10) was checked for the chain
requirement → executable spec → generated manual → receipt/status → artifact
or explicit blocker. Spec references were established with the same
`git grep -o -E "(REQ|NFR)-EVS-[0-9]+" -- 'test/*_spec.spl'` predicate the
plan-acceptance spec uses; manuals, hubs, manifests, and retained artifacts
were checked for on-disk existence; `check-spec-missing-path-vacuity.shs` on
`test/03_system/plan_acceptance/evidence_showcase_spec.spl` re-passed
(1 spec, 0 missing-path references). Receipts requiring a producer outside
this host (QEMU guests, GPU device, local LLM server, physical ARM board,
deployed pure-Simple binary) are marked GAP(external).

Verdict counts: **12 VERIFIED, 7 GAP(external), 9 GAP (missing spec
reference), 3 GAP (artifact/receipt on disk).**

| Requirement | Executable spec | Manual | Receipt / status | Artifact / blocker | Verdict |
|---|---|---|---|---|---|
| REQ-EVS-001 | `test/03_system/app/testing/feature/evidence_showcase_spec.spl` | `doc/06_spec/03_system/app/testing/feature/evidence_showcase_spec.md` | `doc/09_report/verify_evidence_showcase.md` (release-blocked) | root `EVIDENCE_SHOWCASE.md` absent; `README.md`/`FILE.md` links absent | GAP (artifact) |
| REQ-EVS-002 | same spec + `config/evidence_showcase.sdn` | same manual | verify report + config inventory | hubs on disk: `src/os`, `src/app/ide`, `src/app/llm_caret` OK; `src/lib/gc_async_mut/gpu/EVIDENCE_SHOWCASE.md` absent | GAP (artifact) |
| REQ-EVS-003 | same spec | same manual | verify report consistency gate (zero missing links) | status vocabulary enforced in-spec (`contract-only`, `planned`) | VERIFIED |
| REQ-EVS-004 | same spec + `test/01_unit/app/spipe_docgen/showcase_spec.spl` | same manual | verify report | receipt-derived rendering unit-covered | VERIFIED |
| REQ-EVS-005 | `test/01_unit/lib/nogc_sync_mut/spec/scenario_evidence_manifest_spec.spl` + `test/01_unit/app/spipe_docgen/evidence_manifest_spec.spl` | — | verify report | reuses `ScenarioEvidenceArtifact`/`EvidenceReceipt`; no parallel stack | VERIFIED |
| REQ-EVS-006 | `test/03_system/os/evidence/{linux_riscv_qemu_login,simpleos_rv64_login}_evidence_spec.spl` + unit specs | both manuals on disk | in-spec fail-closed `blocked` receipts | live transcript capture needs QEMU guest producer | GAP(external) |
| REQ-EVS-007 | same as REQ-EVS-006 | both manuals on disk | same blocked receipts | live Linux/SimpleOS boot producer external | GAP(external) |
| REQ-EVS-008 | — none references this ID — | — | — | still-evidence class has no executable spec | GAP (missing spec reference) |
| REQ-EVS-009 | `test/03_system/app/simple_2d/gpu_evidence_rung_matrix_spec.spl` | `doc/06_spec/03_system/app/simple_2d/gpu_evidence_rung_matrix_spec.md` | contract-only manifest per verify report | live motion/event capture needs device producer | GAP(external) |
| REQ-EVS-010 | `test/01_unit/app/spipe_docgen/evidence_manifest_spec.spl` | — | verify report (inert-HTML handling gates) | docgen escaping/sandbox unit-covered | VERIFIED |
| REQ-EVS-011 | `test/03_system/app/testing/feature/protocol_evidence_table_spec.spl` + unit spec | `doc/06_spec/03_system/app/testing/feature/protocol_evidence_table_spec.md` | verify report (contract-only manifest) | typed field table rendered in manual | VERIFIED |
| REQ-EVS-012 | `test/03_system/os/evidence/simpleos_qemu_dynamic_db_page_evidence_spec.spl` | manual on disk | in-spec `missing-artifact:` blocked receipts | live SimpleOS web/DB run needs QEMU producer | GAP(external) |
| REQ-EVS-013 | `test/03_system/os/wm/simpleos_wm_fullscreen_spec.spl` exists but does **not** reference REQ-EVS-013 | `doc/06_spec/03_system/os/wm/simpleos_wm_fullscreen_spec.md` | — | missing link: spec lacks the requirement reference; live WM input path also external | GAP (missing spec reference) |
| REQ-EVS-014 | `test/03_system/app/ide/feature/ide_interaction_evidence_spec.spl` | manual on disk | verify report: scenario passes via test runner (1 example, exit 0) | interaction evidence retained outside `app.ide.main` | VERIFIED |
| REQ-EVS-015 | `test/03_system/app/llm_caret/feature/llm_caret_local_model_hello_evidence_spec.spl` | manual on disk | in-spec blocked/local-server receipts | live `hello` exchange needs local LLM server producer | GAP(external) |
| REQ-EVS-016 | `test/03_system/app/simple_2d/gpu_evidence_rung_matrix_spec.spl` | manual on disk | contract-only/blocked rung receipts in-spec | live GPU rungs need device producer | GAP(external) |
| REQ-EVS-017 | `test/03_system/os/evidence/simpleos_physical_arm_clang_hello_evidence_spec.spl` | manual on disk | fail-closed physical-board contract in-spec | physical ARM board + Clang toolchain producer external | GAP(external) |
| REQ-EVS-018 | `test/03_system/app/testing/feature/evidence_showcase_spec.spl` | all 11 planned manuals on disk (checked 2026-12-20) | verify report (10/10 mirrored manuals) + 2026-12-18 7/8 spec receipt | docgen unit specs in `test/01_unit/app/spipe_docgen/` | VERIFIED |
| REQ-EVS-019 | same spec | same manual | verify report modern-SSpec scan gate | no GWT/placeholder flow in owned scenarios | VERIFIED |
| REQ-EVS-020 | same spec | same manual | design/requirements contract documented | repository-wide migration explicitly out of scope | VERIFIED |
| REQ-EVS-021 | same spec | same manual | `doc/07_guide/app/spipe/evidence_showcase.md` on disk | guide + skills consistency | VERIFIED |
| NFR-EVS-001 | — none references this ID — | — | — | freshness policy not tag-linked to a spec | GAP (missing spec reference) |
| NFR-EVS-002 | — none references this ID — | — | — | manifest schema versioning untagged (partially covered by `evidence_manifest_spec.spl` without the ID) | GAP (missing spec reference) |
| NFR-EVS-003 | `test/01_unit/app/spipe_docgen/evidence_manifest_spec.spl` | — | unit receipts | path traversal/MIME/escape validation unit-covered | VERIFIED |
| NFR-EVS-004 | — none references this ID — | — | — | retention roots policy untagged | GAP (missing spec reference) |
| NFR-EVS-005 | — none references this ID — | — | — | media bounds policy untagged | GAP (missing spec reference) |
| NFR-EVS-006 | — none references this ID — | — | — | incremental-perf budget untagged | GAP (missing spec reference) |
| NFR-EVS-007 | — none references this ID — | — | — | text-diagnostics contract untagged | GAP (missing spec reference) |
| NFR-EVS-008 | — none references this ID — | — | — | portable blocker vocabulary untagged | GAP (missing spec reference) |
| NFR-EVS-009 | `test/03_system/plan_acceptance/evidence_showcase_spec.spl` (manual-structure example; file excluded from the reference grep by design) | 11 manuals structurally checked in-spec | 2026-12-18 receipt: example passed (7/8 overall) | deployed-tool human review still open per final review | VERIFIED |
| NFR-EVS-010 | `test/03_system/plan_acceptance/evidence_showcase_spec.spl` (traceability example) | — | **receipt FAIL 2026-12-18**: 11 unreferenced IDs | this table is the compensating artifact; exact missing links enumerated above | GAP (receipt) |

Unreferenced IDs confirmed by the grep predicate on 2026-12-20:
`REQ-EVS-008`, `REQ-EVS-013`, `NFR-EVS-001`, `NFR-EVS-002`, `NFR-EVS-004`,
`NFR-EVS-005`, `NFR-EVS-006`, `NFR-EVS-007`, `NFR-EVS-008`, `NFR-EVS-009`,
`NFR-EVS-010` (NFR-EVS-009/-010 are exercised by the plan-acceptance spec,
which the predicate excludes; the other nine have no covering executable
specification).
