# Feature Requirements – Simple 1.0 Production Readiness

**Date:** 2026-12-06  
**Status:** Active  
**Plan:** [simple_1_0_production_readiness_2026-12-06.md](../../03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md)  
**Design:** [simple_1_0_production_readiness_design.md](../../05_design/simple_1_0_production_readiness_design.md)

---

## Requirements Index

| ID | Priority | Title | Acceptance Gate |
|---|---|---|---|
| REQ-PROD-001 | P0 | Single Attested Phase 4 CLI Handoff & Blocked Receipts for Whole-Test Lanes | Gate 1 |
| REQ-PROD-002 | P0 | Explicit Product Roles, Release Receipt v2, and Fail-Closed Union Promotion | Gate 1 / Gate 5 |
| REQ-PROD-003 | P0 | Windows Strict Bootstrap Backend Policy & Guaranteed Failure-Log Collection | Gate 1 |
| REQ-PROD-004 | P0 | Executable Cross-Engine Language Contract & Semantic Parity Corpus | Gate 2 |
| REQ-PROD-005 | P0 (Service) / P1 | Checked Typed Channels with Authoritative Backpressure vs. Closure Outcomes | Gate 4 |
| REQ-PROD-006 | P1 | Persistent Interactive REPL with Exactly-Once Side-Effect Semantics | Gate 3 |
| REQ-PROD-007 | P1 | Robustness Profile Visibility & Fresh vs. Cached Admission Parity | Gate 2 |
| REQ-PROD-008 | P1 | Accurate Onboarding Docs, Versioned Clean-Host Install Guide, and Honest LSP/DAP Capabilities | Gate 3 |
| REQ-PROD-009 | P1 | Fail-Closed Serial Baud Rate Handling on POSIX/macOS | Gate 4 |
| REQ-PROD-010 | P1 | Offline Frozen-Lock Package Upgrade/Rollback & Portable Deployment Without Checkout | Gate 3 |

---

## Detailed Requirements & BDD Scenarios

### REQ-PROD-001: Single Attested Phase 4 CLI Handoff & Blocked Receipts
- **Description:** Whole-test CI runs (`md`, `comment`, `unit`, `sspec`) shall resolve or build one candidate-matched Phase 4+ full CLI per host and candidate (preserving the Phase >= 3 producer floor; never falling back to Rust seed, Phase 1, or Phase 2), distribute its verified SHA-256 digest and producer identity to all four lanes, and record expected/executed/passed/failed/skipped counts in SDN receipts. If resolution fails, the workflow shall emit a structured `outcome: blocked` receipt with `executed: 0`.
- **Scenario (Full CLI handoff):**
  - **Given** a Stage 3 bootstrap-only compiler lacking `test --help`
  - **When** presented directly to `run-whole-test-lanes.shs`
  - **Then** the runner refuses execution (exit 2), preserves the Phase >= 3 floor, and writes a blocked SDN receipt recording `executed: 0` and the prerequisite build hint; when given a valid Phase 4+ CLI, it verifies the SHA-256 digest and records producer phase, CLI digest, and execution counts.

### REQ-PROD-002: Release Product Roles, Qualification Receipt v2, and Union Promotion
- **Description:** Release artifacts shall declare explicit product roles (`bootstrap_compiler`, `hosted_sdk`, `developer_tools`, `optional_product`) and record `simple-qualification-receipt/2` SDN evidence separating `producer_digest` from `compiler_under_test_digest`. Promotion shall fail closed when any required target receipt is missing, skipped, blocked, unexecuted, digest-mismatched, or used silent backend fallback.
- **Scenario (Union promotion gate):**
  - **Given** a candidate product inventory and a set of target receipts
  - **When** promotion aggregation evaluates the candidate
  - **Then** promotion passes only when every required target has a matching `outcome: passed` receipt with nonzero executed scenarios, zero mandatory skips, and no silent fallback.

### REQ-PROD-003: Windows Failure-Log Staging & Backend Qualification
- **Description:** Windows strict bootstrap CI shall always stage actual bootstrap failure logs (from `build/bootstrap/logs`, `stage2`, `stage3`, and `failure-manifest.env`) into the uploaded failure bundle so log collection never fails with missing files, and shall preserve capability-policy backend admission without silent fallback.

### REQ-PROD-004: Executable Language Contract & MIR Type-Lowering Coverage
- **Description:** Independently authored expected-result fixtures shall verify struct value/reference semantics, list/dict extraction, dictionary insertion/remove/reinsert order across resize, non-ASCII text indexing, builtin vs. user `Option` matching, and MIR type-lowering boundaries, recording the actual engine without silent fallback.

### REQ-PROD-005: Checked Typed Channel Send Outcomes
- **Description:** Typed channels shall preserve backwards-compatible `SendError<T>` / `Channel.try_send` while providing a checked send operation (`try_send_checked`) and bounded queue capacity that distinguish `Accepted`, `Full(value)`, `Closed(value)`, and `UnsupportedTransfer(value)` at the admission point and return ownership of unsent values.
- **Scenario (Channel overload):**
  - **Given** a finite-capacity open typed channel filled to capacity
  - **When** a caller sends an additional unique payload
  - **Then** `try_send_checked` returns `Err(CheckedSendError.Full(value))` retaining ownership; after draining one item, retrying delivers the payload exactly once in FIFO order; after closing, subsequent sends return `Err(CheckedSendError.Closed(value))` while buffered items remain receivable.

### REQ-PROD-006: Persistent REPL Effect Isolation
- **Description:** Interactive REPL evaluation shall execute each accepted submission exactly once in a persistent session instead of re-running accumulated source via temp files. Syntax/type errors shall preserve earlier bindings; `:clear`/`:reset` shall explicitly reset session state.
- **Scenario (REPL effect isolation):**
  - **Given** an active REPL session
  - **When** the user appends one line to a file, evaluates an unrelated read-only expression, and submits invalid syntax
  - **Then** the file contains exactly one line, earlier bindings remain intact, a syntax diagnostic is returned, and the session remains usable.

### REQ-PROD-007: Robustness Profile Visibility & Cached Admission Parity
- **Description:** The compiler shall expose the effective safety profile and `extreme_public_api` disposition (`deny`, `warn_only`, or `off`) plus whether cached SMF/native admission is refused, ensuring fresh and cached builds agree when enforcement is active.

### REQ-PROD-008: Accurate Onboarding, Clean-Host Install Guide, and Honest Tool Capabilities
- **Description:** `README.md` shall have valid repository links (including `doc/04_architecture/runtime/runtime_family_support_matrix.md`) and clear RC status; `simple lsp --help` shall point to the canonical repository; `LocalAdapter` DAP capabilities shall not advertise unimplemented watchpoints, reverse stepping, or address breakpoints; a versioned clean-host install guide shall be published under `doc/07_guide/install/`.

### REQ-PROD-009: Fail-Closed Serial Baud Rate Handling
- **Description:** POSIX/macOS `rt_serial_open` (`src/runtime/runtime_core_io_exports.c`) shall reject unsupported baud rates cleanly (returning handle `0`) rather than silently falling through to an arbitrary default baud speed.

### REQ-PROD-010: Offline Frozen-Lock Upgrade Failure & Portable Deployment
- **Description:** Frozen-lock offline installs shall preserve the active previous generation if staging or activation of a newer version fails or has an expired snapshot, and built applications shall run on a clean host without a compiler checkout.
