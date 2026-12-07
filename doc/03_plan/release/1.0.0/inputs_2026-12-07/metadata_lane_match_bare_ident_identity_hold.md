# Targeted identity adjudication — hold, not alias

Pinned release `4a2ca81ce42900e2181e8893bfa685da761e3aa3`.

Two separate physical canonical records exist in `doc/08_tracking/bug/bug_db.sdn`:

| ID | Row | Priority | Lifecycle | Historical source | Source line | Raw row SHA-256 |
|---|---:|---|---|---|---:|---|
| `match_bare_ident_const_irrefutable` | 3288 | P2 | closed | `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl` | 2794 | `d30983b6be0d0d8355004197c6379afe26650f794ba9802cce924ebd5e5b5e3f` |
| `match_bare_ident_const_irrefutable_2026-07-20` | 5068 | P1 | closed | `src/compiler/10.frontend/core/interpreter/eval.spl` | 0 | `fa8be158b549fd120bb954c505220c3baeafec89f58727cdc655acf37525540f` |

The undated row explicitly cites `doc/08_tracking/bug/match_bare_ident_const_irrefutable_2026-07-20.md` in its historical evidence field; its title and the document heading share the distinctive constant-pattern behavior. However, the dated document stem **already has its own exact canonical record** (different priority, source, created and updated dates). No evidence authorizes collapsing the two rows. The document blob is `0a23f139d86ae27d73db34fb79553b3a6482e625`. Its line 2 reports OPEN owner triage 2026-09-16 and line 74 retains historical still-open observations; both canonical rows say closed. That lifecycle drift is not resolved by registration.

Existing registration checker explicit `bug_alias` mechanism has no mapping for this pair (blob `e40065eda5202153c45fb96ec979885241fb160e`). An alias from the dated document to the undated row would divert a document with an already valid exact identity and risk masking the separate dated row. Therefore **do not create an alias, note, duplicate row, or lifecycle edit**. Hold for owner duplicate/relationship adjudication and reconciliation of conflicting lifecycle evidence. No checker-count reduction is claimed.

Audit-only; no repository changes, no wider rescan.
