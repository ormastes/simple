# Literal identity assertions in duplicated language smoke specs

- **Status:** FIXED (P2)

The tracked inventory contains 48 `auto_coverage_N_spec.spl` files: 12 each in app, compiler/coverage, compiler_core and lib. Every file declared 20 cases and began with `check(1 == 1)` and `check("a" == "a")`. All 48 appeared in the captured cold selection, but only the 12 app copies have receipts in the retained 56-file/52-functional-candidate campaign subset. Those receipts contain 240 raw passing verdicts, including 24 literal identities; no execution is inferred for the remaining 36 files.

Only the common prefix changed. The header now attributes these files to language-smoke evidence. The two replacement cases call parameterized integer/text equality helpers with both equal and unequal inputs, so an always-true or always-false implementation fails. The legacy describe-group name remains stable for receipt continuity. Every byte from the `test 3` declaration through EOF is preserved individually in all 48 files, including seven existing body variants. There were no existing mirrored manuals to update and no new features or 48 manuals were invented.

Static checks prove that all 48 new prefixes are byte-identical, SHA-256 `8f43ae88b435af38ae598cc26d393ed5a4d1a5745dd3d01bbc7f1774b5f1ae04`. One physical representative under fixes `.simple/test/auto-coverage-quality` executed exactly the two new cases: two passed, zero failed, 115ms test duration. The external observer recorded exit 0 in 48.940s, peak aggregate RSS 348229632 bytes and private memory 383799296 bytes, with neither the 12GiB nor 300-second guard reached. No additional copies of either criterion, or old 18-case suffixes, were executed.

The admitted P1 producer SHA-256 is `6a34e043d409575d97018a1909764863936f291dba75a9c1ebcaf518b7024c5b`. Shared spec/runtime/runner/audit source hashes were unchanged before and after execution. This is interpreter functional evidence only; it does not establish product-feature, native runtime, or MC/DC coverage. Provider token counts and comparable-cohort averages/ratios are unavailable.

Detailed path/hash groups, exact suffix preservation and execution receipts are retained under `C:/dev/simple/build/verify/windows-whole-tests-20261130/auto-coverage-quality*`.

## Verification 2026-12-07 (ARM64 Linux, goal-a2-a2-6)

- Verified all 48 `auto_coverage_*_spec.spl` files across `app`, `lib`, `compiler/coverage`, and `compiler_core` share one unique prefix SHA-256 (`7514f0cc98c9d2d78e70f2b8a6e985b6ceeb95c4fb04d9f4fe4b437b9c161647`) and contain zero `check(1 == 1)` or `check("a" == "a")` tautologies.
- Seed T0/SSpec interpreter (`bin/local/simple test --mode=interpreter --no-db --no-session-daemon`):
  - `test/01_unit/app/auto_coverage_1_spec.spl`: 20/20 PASS
  - `test/01_unit/lib/auto_coverage_1_spec.spl`: 20/20 PASS
  - `test/01_unit/compiler/coverage/auto_coverage_1_spec.spl`: 20/20 PASS
  - `test/01_unit/compiler_core/auto_coverage_1_spec.spl`: 20/20 PASS
