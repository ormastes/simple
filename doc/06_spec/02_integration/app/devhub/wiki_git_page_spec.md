# DevHub Immutable Bare-Git Wiki Page Reader & CAS Writer Specification

- **Section ID:** `devhub-wiki-git-page`
- **Source Owner:** [`wiki_git_page_v1.spl`](../../../../src/app/devhub/wiki_git_page_v1.spl)
- **Executable SSpec:** [`wiki_git_page_spec.spl`](../../../../test/02_integration/app/devhub/wiki_git_page_spec.spl)
- **Native Multi-Process Fixture:** [`main.spl`](../../../../test/fixtures/devhub/wiki_git_page/main.spl), [`run.shs`](../../../../test/fixtures/devhub/wiki_git_page/run.shs)

## Purpose and Audience

Verifies DevHub's revision-checked bare-Git Wiki page boundary (A4): immutable blob-mode-checked Markdown reads at current or historical commits, per-draft isolated bare-scratch preparation, live authority + durable-intent validation before ref CAS publication, idempotent operation tracking, and multi-process compare-and-swap contention under `refs/heads/wiki`.

| Requirement | Scenario | Expected Verification |
|---|---|---|
| `REQ-A4-WIKI-GIT-PAGE-CAS-001` | Immutable read & tree mode validation | `read_current_page` verifies exact `expected_head_oid`, rejects non-`100644` modes (e.g., `120000` symlinks with `wiki_page_unsafe_mode`), checks 1 MiB quota + strict UTF-8, and `read_at_commit` preserves historical content after newer commits. |
| `REQ-A4-WIKI-GIT-PAGE-CAS-001` | Isolated draft preparation & competing drafts | `Read` permits fail with `wiki_write_denied`; two drafts pinned to `C0` publish atomically once (`C1`) and return `Conflict(current_oid: C1)` for the stale second draft without corrupting refs or shared worktree state. |
| `REQ-A4-WIKI-GIT-PAGE-CAS-001` | Mid-flight revocation, intent failure, duplicate op & concurrent race | Revoking the session or refusing `acknowledge_intent` between `prepare_draft` and `publish_draft` aborts cleanly; duplicate `operation_id` is rejected; two concurrent native processes leave 1 winner, 1 conflict, zero bare-repo `index`, and clean `git fsck --strict`. |
