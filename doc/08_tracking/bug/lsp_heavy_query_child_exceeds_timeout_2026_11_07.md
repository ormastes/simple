# Tracking index: lsp_heavy_query_child_exceeds_timeout_2026_11_07

- Bug ID: lsp_heavy_query_child_exceeds_timeout_2026_11_07
- Status: closed (2026-12-23)
- Severity: P2

Distinct canonical tracker identity at pinned release `dcf9d3a9d97fbc75281a1d6675655ef060329b2c`: `doc/08_tracking/bug/bug_db.sdn` line 3027. The recorded source is [doc/08_tracking/bug/lsp_refactor_tooling_audit_2026_11_07.md](lsp_refactor_tooling_audit_2026_11_07.md).

The existing shared report [lsp_refactor_tooling_audit_2026_11_07.md](lsp_refactor_tooling_audit_2026_11_07.md) explicitly references this identity at line(s) 16. This note links the separate record to that report; it is not an alias, a new reproducer, or a fresh verification receipt.

Fixed by PR #7874 (2026-11-08; on release inside the squashed history commit `7a26d97c111`), which measured 75 to 86 s before and 32 s after.

Closed 2026-12-23: the child returns the quickfix in 41 to 43 s on the seed (limit
60 s, host at load 47 to 49), and a live `simple lsp` session answers codeAction with one
action. Specs: `lsp_heavy_query_child_result_spec.spl` 2/2,
`heavy_query_failure_spec.spl` 6/6, `query_heavy_import_budget_spec.spl` 2/2.
Evidence: `doc/08_tracking/evidence/vpclean_l7_2026-12-23.md`.
