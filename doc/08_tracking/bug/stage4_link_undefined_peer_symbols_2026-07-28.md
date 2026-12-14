# Stage4 full-CLI link: undefined peer-code symbols (link stage reached)

- **Date:** 2026-07-28
- **Lane:** stage4 one-binary link (core-c-bootstrap), after all compile + archive blockers cleared
- **Status:** resolved-disappeared 2026-12-11 — both peer symbols resolved at release/1.0.0 (see dated note at end)

## Progress
Every earlier blocker is fixed and at origin: compile 1584/1584 green (closefrom,
gui_backend import, formula split), archive fingerprint (runtime_contracts.c added,
a7ac45b7), archive symbol audit (duplicate simple_contract_check removed, f3c4b9d6).
The build now reaches the final LINK and fails on 2 undefined symbols:

```
"_resolved_theme_fingerprint", referenced from
    _ui_dot_web__html_css__generate_css (mod_251.o)
"_run_test_api_server_with_inject", referenced from
    _office__sheets__access_server__run_calc_access_server (mod_165.o)
```

## Root (genuine missing/renamed defs, NOT compiler)
1. **resolved_theme_fingerprint** — `src/app/ui.web/html_css.spl:8` imports it from
   `nogc_sync_mut.ui.theme_package`, but that module defines/exports
   `theme_package_fingerprint` (theme_package.spl:113,1088), NOT
   `resolved_theme_fingerprint`. Stale caller from the glass-theme work — likely a
   rename the caller didn't follow (html_css.spl:26 calls it). Fix owner: theme/UI.
2. **run_test_api_server_with_inject** — defined `src/app/ui.standalone/bootstrap.spl:36`,
   imported+called by `src/app/office/sheets/access_server.spl:7,23`. A test-api
   server referenced from the office/sheets production closure; either the definition
   isn't reaching the linked set (module not in closure / not exported from the
   package mod) or the office→ui.standalone dependency shouldn't be in the prod lane.

## Note
These are the last-known link errors; there may be more behind them. The stage4
full-CLI closure has an open tail of peer app-code linkage issues across sessions.
The autonomous deploy loop will produce a clean build + deploy the O(1) runtime
perf fix once the tip links cleanly.

## Update 2026-07-28 (triaged)
1. **resolved_theme_fingerprint — FIXED (this session).** Genuine missing symbol:
   `theme_package` exports `theme_package_fingerprint(theme_id) -> text` (loads +
   resolves the package internally), not `resolved_theme_fingerprint`. Repointed
   `html_css.spl` import + call to `theme_package_fingerprint` (signature-identical,
   semantically the resolved fingerprint).
2. **run_test_api_server_with_inject — MANGLER BUG, not a source issue.** Defined
   (bootstrap.spl:36), exported (__init__.spl:2), explicitly imported
   (access_server.spl:7), NO competing wildcard, NO other def/extern — yet emitted as
   a BARE extern. The function takes a `fn(UIEvent)` closure parameter; the mangler
   appears to bare-extern calls to functions with fn-type params (same family as the
   _text_index_len bare-extern, mangle.rs). Needs the compiler-side mangler fix
   (Codex), not a per-site source change — the call site is already correct.

## Refinement 2026-07-28 (after theme fix landed)
Rebuild with the theme fix pushed: `resolved_theme_fingerprint` is GONE, leaving
EXACTLY ONE undefined symbol — `_run_test_api_server_with_inject`. So the
bare-extern is NOT broadly systemic (a general fn-param mangler bug would leave
many undefined symbols); it is specific to this single call. Narrows the Codex
investigation: not "all fn-param calls" but something particular to this
function/callsite (candidates: the `ui.standalone` dotted package-name path, the
specific fn-type param signature `fn(UIEvent)`, or this module's discovery/export
into the closure). One symbol from a clean full-CLI link + deploy.


---

## Lane disposition 2026-11-13 (p3-misc-b)

link-stage peer-code symbol defects; owner: stage-4 link lane (needs full-CLI link runs this lane cannot perform).
## Closed 2026-12-11 (subsystem plan 4 bootstrap-gated triage, a10fa9d4/sub4)

Static re-verification at `release/1.0.0` `9646b50035e`. Statically verified: neither undefined symbol
is still emitted:

1. `resolved_theme_fingerprint`: repointed in `db98e38b5e4`. The symbol has 0 hits in
   `src/` and `src/app/ui.web/html_css.spl:5,22` import and call `theme_package_fingerprint`.
2. `run_test_api_server_with_inject`: `3fc056ba933` ("unify Calc TUI and UI access
   surface") removed the `src/app/office/sheets/access_server.spl` call that pulled it into
   the office closure. That file now uses `run_calc_access_session_host`. The mangler class
   (an ambiguous facade-crossing public helper emitted as a bare extern) was fixed in
   `29396416f44`, and `mangle_symbol_tests.rs:284` names this symbol.

The remaining full-CLI link blocker is the unresolved-runtime-provider class. It stays open
in `stage4_full_cli_unlinkable_579_unresolved_runtime_symbols_2026-09-01.md`.
