# Class scoped visibility stops WEB native compilation

Status: closed (P1) — verified 2026-12-14 on simple-bootstrap-1.0.0-rc.74-linux-aarch64

Actual a0 source/aa404 producer WEB closure fails worker_owner229, h2_connection116, worker_wire36 at pub(package) me/static/field declarations. The class parser consumed pub only, leaving the parenthesis for the class member dispatcher. The top-level visibility owner already consumes this syntax and returns package. Source repair shares that owner and stores its exact result on methods. Tests are AUTHORED_UNEXECUTED.

Field syntax qualification is separate from field access control: CoreDecl retains field names/types/defaults/bits but no field visibility array, and flat_parser_field_from_nodes constructs Visibility.Private. This existing metadata loss is not repaired or qualified here. Unknown textual scopes retain the existing top-level warning/public recovery policy; malformed delimiter/nonidentifier regressions assert parser errors. No source visibility workaround or widening to pub was applied.

Canonical bug DB ID: class_scoped_visibility_parser_failure_2026_10_10. Source repair commit: 43601a167aa75e2639479dcf8d0cf478e7cf0fb8. Qualified DB-tool reconciliation is pending until the full pure-Simple CLI is built.
Nearby source-review prevention: only invoke the visibility helper for pub or a pri marker without a following colon. An ordinary field named pri must remain a field; sixth authored scenario distinguishes it from pri me. UNEXECUTED.

**Revalidated 2026-11-02: still plausible because OPEN (P1); no merged fix commit with a passing regression is cited in this doc.**

## Verification & Closure 2026-12-14 (Wave 5 Lane 2 — `rc-74` aarch64)

- **Status:** `closed` (updated 2026-12-14)
- **RC binary:** `simple-bootstrap-1.0.0-rc.74-linux-aarch64` (digest `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`, ancestor `da3618d33f3e1bd44482cfab9abe8398bf0c1505`)
- **Fix commit:** `43601a167a` is an ancestor of `da3618d33f3e1bd44482cfab9abe8398bf0c1505`.
- **Workarounds:** `git grep -n "@workaround.*class_scoped_visibility" src/` -> none.
- **Native `rc-74` LLVM `--entry-closure` probe (`class_vis_probe.spl`, `exit=0`):**
  - Build: 25.63s wall, 451476 kB peak RSS; Run: 0.00s wall, 1088 kB peak RSS.
  - Output: `pkg=17 pri=5 bumped=17 total=22`.
- **Interpreter specs (`--mode=interpreter`, `SIMPLE_BIN=$RC74_SIMPLE`):**
  - `reproducer=test/01_unit/compiler/parser/class_scoped_visibility_spec.spl`: `6/6` PASS (`exit=0`).
  - `prevention=test/01_unit/compiler/parser/class_pri_field_and_scoped_member_prevention_spec.spl`: `2/2` PASS (`exit=0`).
