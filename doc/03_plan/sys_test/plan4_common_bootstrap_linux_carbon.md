# System Test Plan — Plan 4: Common Bootstrap on Linux (`release/1.0.0`)

**Date:** 2026-12-11 (KST)
**Source Decision Plan:** [plan4_common_bootstrap_linux_plan_2026-12-11.md](../release/1.0.0/plan4_common_bootstrap_linux_plan_2026-12-11.md)
**Requirements:** [Feature Reqs](../../02_requirements/feature/plan4_common_bootstrap_linux_carbon.md) · [NFR Reqs](../../02_requirements/nfr/plan4_common_bootstrap_linux_carbon.md)
**Architecture & Design:** [Carbon Architecture v1](../../04_architecture/infra/plan4_common_bootstrap_linux_carbon_v1.md) · [Carbon Detail Design v1](../../05_design/infra/plan4_common_bootstrap_linux_carbon_design_2026-12-11.md)

---

## 1. SPipe Test Policy & Mirror Contract

1. **Executable Specs Under `test/` Only:**
   - Governance/System specs live under `test/03_system/app/compiler/feature/plan4_common_bootstrap_linux_*_spec.spl`.
   - Unit/Integration reproducer & prevention specs live under `test/01_unit/.../*_spec.spl` and `test/02_integration/.../*_spec.spl`.
   - Mirrored human-readable manuals live under `doc/06_spec/.../*_spec.md`.
   - Hard layout invariant: `find doc/06_spec -name '*_spec.spl' | wc -l` MUST equal `0`.
2. **Built-In Matchers & Real Assertions Only:**
   - Allowed matchers: `to_equal`, `to_be`, `to_be_nil`, `to_contain`, `to_start_with`, `to_end_with`, `to_be_greater_than`, `to_be_less_than`.
   - Zero `pass_todo`, zero `expect(true).to_equal(true)`, zero empty `it` bodies, zero silent no-op helper stubs.
3. **Typed Evidence Captures:** Every scenario captures real `exec`, `artifact`, `log`, or `text` outcomes tied to the exact producer binary SHA-256 and source revision (`f53641eedff` onward).

---

## 2. System Scenario & Traceability Matrix (`P4L-SYS-01`–`P4L-SYS-12`)

| Scenario ID | Linked REQs / NFRs | Steps & Real Assertions | Negative Control | Target Spec |
|---|---|---|---|---|
| **P4L-SYS-01** | `REQ-P4L-001`, `REQ-P4L-002`, `REQ-P4L-016` | Parse verbatim Plan 4 register (`26` TODOs + `50` Bugs = `76` rows, `0` duplicates) and Design master register; assert 1:1 coverage across all `76` IDs and verify `bug-claim.shs` rejects already-claimed or blocked rows. | Missing/duplicate ID or stale-claimed bug triggers fail-closed refusal (`exit 3`/`1`). | `plan4_common_bootstrap_linux_governance_spec.spl` |
| **P4L-SYS-02** | `REQ-P4L-003`, `NFR-P4L-006` | Execute `sh scripts/bootstrap/bootstrap.shs --from=1 --to=7 --with-p6 --with-p7 --dry-run` and `--path-check` on Linux `x86_64`; assert all 7 `PHASE_PLAN|phase=1..7` rows and `PATH_SUMMARY|...|actions=54|status=PASS` plus `fast-verify-bootstrap-scripts.shs` PASS. | Unknown flag (`--bad-flag`) exits `2` (`error`). | `plan4_common_bootstrap_linux_governance_spec.spl` |
| **P4L-SYS-03** | `REQ-P4L-004`, `NFR-P4L-005` | Compile & run reproducer + prevention specs for the 4 `seed_*_2026-12-10` closure/array-literal E1003 bugs and `TODO 1134` narrow-int range checks on the Phase-1 Rust seed binary. | Bound closure called with wrong scalar (`e(2.5)`) or alias crossing signature fails with `E1003`. | `test/01_unit/compiler/hir/seed_*_spec.spl` |
| **P4L-SYS-04** | `REQ-P4L-006`, `NFR-P4L-004` | Exercise `verified_cas_store.spl` copied-slice non-escape (`TODO 1142`) and `parser_stmts.spl` indented `if`-expression `else:` (`parser_parity_if_expression_else_indent_2026-11-15`) + `TODO 1138` prescan/surface `@extern` alias links on admitted Stage-2 `simple`. | Genuine short-borrow escape and malformed orphan `else:` are rejected cleanly. | `verified_cas_short_borrow_non_escape_spec.spl`, `parser_if_expr_indented_else_*_spec.spl`, `prescan_surface_extern_alias_link_spec.spl` |
| **P4L-SYS-05** | `REQ-P4L-005`, `NFR-P4L-001`, `NFR-P4L-002` | Assert `TODO 881` worker pricing admits `>= 2` workers on a `31 GiB` tree budget using measured `12 GiB` RSS while rejecting `< 2`-worker budgets (`MemoryMax=20G`). | Undersized `20G` scope triggers explicit refusal (`exit 125` / refusal reason), never silent OOM. | `test/01_unit/app/cli/stage2_cli_build_worker_pricing_spec.spl` |
| **P4L-SYS-06** | `REQ-P4L-005`, `NFR-P4L-004` | Import every symbol from `std.platform` (`host_os`, `host_arch`, `resolve_command`, `to_native_path`, `is_linux`, `dir_sep`) and run `check-module-file-dir-ambiguity.shs`; assert zero dead-file shadowing. | Duplicate file-vs-directory module pair outside baseline fails the ambiguity ratchet. | `platform_module_unification_spec.spl` & `_prevention_spec.spl` |
| **P4L-SYS-07** | `REQ-P4L-008`, `REQ-P4L-012`, `NFR-P4L-005` | Invoke hardened `scripts/check/*.shs` (`TODO 324`) with `SIMPLE_BIN` pointing at a Rust seed banner; assert exit `2` (`ERROR — nothing was checked`), never exit `0`. | Seed-banner binary or missing binary returning `exit 0` fails the gate. | `plan4_common_bootstrap_linux_governance_spec.spl` |
| **P4L-SYS-08** | `REQ-P4L-012`, `NFR-P4L-002` | Measure `rt_string_char_code_at` across 256 KB non-ASCII vs ASCII-prefixed strings (`string_char_code_at_o_index_fallback_on_non_ascii_text_2026-08-28`) and random-seek correctness; assert linear `< 3x` ratio and exact codepoints. | Random backward/forward seeks do not return stale cached offsets. | `string_char_code_at_non_ascii_{linear,random_seek}_spec.spl` |
| **P4L-SYS-09** | `REQ-P4L-012`, `NFR-P4L-006` | Audit compiler/bootstrap specs for nonexistent product paths (`specs_assert_against_nonexistent_product_paths_2026-08-10`); assert repaired specs reference real committed paths. | Negative test referencing a nonexistent `.spl` path fails path-existence audit. | `test/01_unit/app/compiler/spec_product_path_existence_spec.spl` |
| **P4L-SYS-10** | `REQ-P4L-006`, `REQ-P4L-007`, `REQ-P4L-008`, `NFR-P4L-001` | Run Linux `x86_64` `phase2`..`phase5` under `MemoryMax=64G`, verifying `Hello` compile+run, `G-P4A-DYN-SPY-SANITY`, Stage-4 link closure, Stage-5 essentials, and `TODO 510` tiny-spec RSS (`<= 3.5 GiB`). | Unexecuted `Hello` or `> 3.5 GiB` tiny-spec RSS fails admission. | Stage-2/3/4/5 CI & Plan 4 stage-receipt suite |
| **P4L-SYS-11** | `REQ-P4L-009`, `REQ-P4L-013`, `REQ-P4L-014` | Run `phase6.shs` & `phase7.shs` (`SIMPLE_LINKER=internal`, `TODO 804`) when P4 release `simple` is admitted, and emit `simple.plan4.stage-receipt/v1` for Plans 2 & 3 + cross-host requests. | Tampered producer SHA-256 or missing `p4_bin` fails/skips explicitly (`exit 75`). | `plan4_common_bootstrap_linux_stage_receipt_spec.spl` |
| **P4L-SYS-12** | `REQ-P4L-015`, `NFR-P4L-004`, `NFR-P4L-006` | Verify `check-bug-close-evidence.shs`, `bug-db-shard.shs check`, `check-sdn-crc32-sealed.shs`, `build-carbon-libs.shs --check-versions`, `direct-env-runtime-guard.shs`, and `0` `*_spec.spl` under `doc/06_spec/`. | Single-spec or identical reproducer=prevention `close_evidence` fails `check-bug-close-evidence.shs` (`exit 1`). | Repo audit & close-evidence gates |
