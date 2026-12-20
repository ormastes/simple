# FFI audit finding reports call a missing MarkdownBuilder h4 method

- **Status:** FIXED (P2)

The replaced audit spec now exercises18 real FFI collector/report criteria, rather than18 constant placeholders claiming unrelated security/dependency features. A bounded requirements check found no APP-AUDIT-001 declaration promising those invented checks; this change adds no development tags or new API exports.

## Actual cause and repair

`src/app/audit/ffi_usage.spl` generate_report uses md.h4 for each finding file heading. `src/app/utils/markdown.spl` implemented generic heading(level,text), h1, h2 and h3 but no h4. Three actual path/line/grouping criteria therefore failed with method h4 not found. The minimal repair is me h4(text) forwarding to self.heading(4,text), consistent with the existing methods. No report expectations were weakened.

Two additional first-run failures were test authoring errors: an arrow was lost while transferring source through a shell pipe, and an unescaped brace in an expected import string interpolated a function. The test now contains actual UTF8 U+2192 and the same canonical escaped-brace spelling used by the production renderer. These were not production renderer failures.

## Scoped validation

P1lazy5 build156d68b87ed07d900f0ee4b354a390bd026bf5f0, SHA2566a34e043d409575d97018a1909764863936f291dba75a9c1ebcaf518b7024c5b. The original new18criterion run executed18:13passed5failed, exit1,81.4seconds, peak921.1MiB. After the narrow repair, only the five failed criteria executed:5passed0failed, exit0,61.9seconds, peak920.3MiB. Neither resource guard terminated a run; host-free memory stayed above4GiB. The earlier13 bodies match final source byte-for-byte and were not replayed. This is honest criterion reconciliation, not a claimed final18case full-file rerun or native producer qualification.

Every executable fixture was physically under fixes/.simple/test, with explicit fixes project/lib affinity. Each collector used an owned unique cwd containing only its tiny flat src/test fixtures, restored cwd before returning assertions, and removed its exact owned directory. Only private read collectors and pure renderer were called under normal test privilege; no main/audit_ffi_usage/analyze_* or real checkout scan/mutation was called. No pub/export was added. Source text heuristics and flat discovery limits remain explicit.

Raw first and repaired receipts, guard timings, source pins and preserved-thirteen.sdn are under common build/verify/windows-whole-tests-20261130/whole-policy-ready/audit-quality-triage. Matching generated manual and one final blocker scan are retained separately. The fixing claim remains codex-windows-audit-real-boundaries-20261201 for root integration; no commit or merge is claimed here. Per-bug provider token telemetry is unavailable.

## Verification 2026-12-07 (ARM64 Linux, goal-a2-a2-6)

- Verified `src/app/utils/markdown.spl:37` implements `me h4(text: text)` forwarding to `self.heading(4, text)`.
- Seed T0/SSpec interpreter (`bin/local/simple test --mode=interpreter --no-db --no-session-daemon`):
  - `test/01_unit/app/audit/audit_spec.spl`: 18/18 PASS
  - `test/01_unit/app/utils/markdown_builder_spec.spl`: 2/2 PASS
