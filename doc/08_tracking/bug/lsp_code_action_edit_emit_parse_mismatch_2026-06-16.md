# Bug: LSP code-action edits never apply — emitter/parser mismatch (+ interp substring snag)

**Status:** CLOSED (`fixed`, 2026-11-28 / 2026-12-11 — matches `doc/08_tracking/bug/db/lsp_code_action_edit_emit_parse_mismatch_2026-06-16.sdn`)

## Note 2026-11-25 (p2w3-af lane, release/1.0.0 @ 7fc1bd04349)

- **Defect 1 (parser reads flat keys nothing emits): fixed in source.**
  `_parse_code_action` no longer exists; the conversion boundary is now
  `lsp_code_actions_convert_output` (`src/lib/nogc_sync_mut/lsp/lsp_code_action.spl:282`),
  which consumes the nested `edit`/`documentChanges` shape via structured
  `JsonValue` parsing, preserves serialized empty-string deletion edits, and
  marks malformed edits `disabled` instead of dropping them silently.
- **Defect 2 (emitter brace imbalance): moot in source.** The emitter
  (`src/app/cli/query_navigation.spl` `query_code_actions`) no longer builds
  edit JSON from `ep.push("{\"range\":{")`-style string literals at all; it
  constructs `JsonValue` trees (`lsp_query_code_action`,
  `lsp_code_action_text_edit`) and serializes them, so the `}}`-collapse can
  no longer corrupt the emitted JSON on this path.
- **Defect 3 (root cause, `string_literal_double_brace_collapse_2026-06-16`):
  still live on the pinned seed.** Re-probed 2026-11-25 with
  `bin/simple.exe run`: `print("{{a}}")` prints `{a}` and `print("x}}y")`
  prints `x}y` (Rust seed v1.0.0-rc.1, Windows). That lexer defect is
  compiler-tree work outside this lane's scope.
- **Verification remains blocked:** the six authored scenarios in
  `test/01_unit/app/lsp/code_action_edit_roundtrip_spec.spl` (present in
  tree) cannot run here — spec mode fails repo-wide at this HEAD with
  `unknown decorator '@representation_boundary'` on the pinned seed, and no
  qualified self-hosted runtime is deployed. Per the 2026-11-03 canonical
  note, this row stays **OPEN — TEST_BLOCKED** pending those checks; the
  notes above are code-inspection + probe evidence, not behavioral proof.

## Triage 2026-09-13 — STILL OPEN: its named root cause still reproduces
- **measured** — the entry names `string_literal_double_brace_collapse_2026-06-16` as the
  blocker for the in-place fix, and that bug still reproduces: `print("{{a}}")` prints
  `{a}` under `bin/simple run` (Rust seed v1.0.0-rc.1, Windows).
- **inferred** — with the blocking lexer defect live and unfixable from this pass (compiler
  tree frozen by a concurrent bootstrap), the emitter/parser mismatch cannot be closed.

- **ID:** lsp_code_action_edit_emit_parse_mismatch_2026-06-16
- **Severity:** P2 (LSP quickfix/refactor actions surface but apply no edit)
- **Area:** lsp / app
- **Status:** closed (`fixed`, 2026-11-28; see Closure note below)
- **Found during:** reliable-mode plan P1 / R3 (doc/03_plan/compiler/reliable_mode/reliable_mode_plan.md)

## Summary
`textDocument/codeAction` returns actions whose **workspace edit is empty**, so accepting
a quickfix changes nothing. Two independent defects in the code-action chain, plus an
interpreter string-op snag that blocked the in-place fix.

## Defect 1 — parser reads flat keys nothing emits (CONFIRMED)
`src/lib/nogc_sync_mut/lsp/lsp_handlers.spl` `_parse_code_action` reconstructs the edit
only from flat keys `newText` / `editLine` / `editCol` / `editEndLine` / `editEndCol`
(the `if new_text != "" and edit_line != "":` branch). Grep confirms **nothing emits
`editLine`/`editCol`** — they appear only in that function. So the branch never runs and
the action returns `{title, kind}` with no `edit`.

Meanwhile `src/app/cli/query_navigation.spl` `query_code_actions` emits the **standard
nested** shape: `"edit":{"changes":{<path>:[{"range":{"start":{..},"end":{..}},"newText":..}]}}`.
The parser and emitter were never aligned.

## Defect 2 — emitter brace imbalance (ANALYSIS-derived; needs empirical confirm)
In `query_navigation.spl` the per-edit element is built from these pushes:
```
ep.push("{\"range\":{")
ep.push("\"start\":{\"line\":{rep.line},\"character\":{rep.column}},")
ep.push("\"end\":{\"line\":{rep.line},\"character\":{rep.column + (rep.end - rep.start)}}")
ep.push("},\"newText\":{emitter.encode_string(rep.new_text)}}")
```
Treating `{..}` interpolations as their values, push3 emits `"end":{..}}` (end-close **plus
an extra** `}`) and push4 starts with `}`, yielding `...}}},"newText":..}` — one closing
brace too many, so the element object closes before `,"newText"` (dangling key) with a
trailing unbalanced `}`. Expected element: `{"range":{"start":{..},"end":{..}},"newText":".."}`.
**Fix:** push3 should end with a single `}` (close `end` only); push4's leading `}` closes
`range`. Confirm by capturing raw `code-actions` output before changing (the empirical
capture attempt in the originating session returned no rows — invocation/trigger needs
re-checking: `bin/simple run src/app/cli/query.spl code-actions <file> <line>`).

## Defect 3 — ROOT CAUSE (corrected): `}}` collapses in string literals
The attempted parser fix `_extract_emitted_range` appeared to mis-extract by one `}`. That
was a **red herring**: the bug is **`string_literal_double_brace_collapse_2026-06-16`** —
`{{`/`}}` inside ANY string literal collapse to a single brace. The probe inputs (built with
`}}` literals) were silently corrupted, so substring/loops operated on mangled data.
`text.substring` is NOT buggy. Crucially, the EMITTER has the same disease: `query_navigation`
builds the edit JSON with `}}` string literals, so Defect 2's "brace imbalance" is really this
collapse — the emitted JSON is genuinely missing closing braces and is malformed on the wire.

See [[string_literal_double_brace_collapse_2026-06-16]] for the minimal repro and the
build-via-concatenation workaround.

## Proposed fix (next session)
1. Fix Defect 2 (one brace in `query_navigation.spl` push3) and empirically confirm valid JSON.
2. Rewrite `_parse_code_action` to consume the nested `edit.changes` (extract `range` +
   `newText`, rebuild `documentChanges` with the request URI) — avoid the quirky
   `substring` scan; prefer a single shared serializer used by both CLI and LSP.
3. Add an LSP-level regression: a known fixable lint → `textDocument/codeAction` → assert a
   non-empty workspace edit with the correct range + newText.
4. Isolate Defect 3 and file separately if it reproduces outside this context.

## Repro
1. Open a `.spl` file with a fixable construct (e.g. `Foo.new()`).
2. Request a code action on that line; accept the offered quickfix.
3. Observed: no text change. Expected: the constructor rewrite applies.

## 2026-11-03 residual deletion-edit repair candidate

Current source already forwards nested range edits, but both nested and legacy
branches require decoded `newText != ""`. This drops valid deletion edits. The
candidate distinguishes a serialized JSON string (including `""`) from a missing
or null field, and forwards that serialized string without decoding/re-escaping
it. This also retains escaped insertion text through the existing raw-field owner.

`lsp_code_actions_from_query_output` is the pure conversion boundary shared by
the live request handler and six authored regression scenarios in
`test/01_unit/app/lsp/code_action_edit_roundtrip_spec.spl`.

Status: source candidate, **verification pending**. No qualified self-hosted
runtime is deployed in `bin/release`; tracked `bin/simple.exe` was independently
identified as a Rust bootstrap seed and was not used for normal tests. No runtime
PASS, client application success, producer qualification, or closure of the
historical emitter/brace-collapse report is claimed. Core/library/MCP checks and
native smoke remain pending. See the authored manual at
`doc/06_spec/01_unit/app/lsp/code_action_edit_roundtrip_spec.md`.

## Canonical database reconciliation — 2026-11-03

OPEN; source candidate PR #6293 MERGED at aea5d7eecfc57d497c0fb860be11782d18366055. It preserves empty deletion edits and serialized escaped text. TEST_BLOCKED: six authored protocol scenarios, compiler/lib/MCP/LSP checks and native smoke UNRUN without a qualified self-hosted runtime. Await those checks; static checks are not behavioral proof. This merged residual deletion-edit repair does not prove closure of the historical emitter/brace-collapse umbrella.

## Closure 2026-11-28 (synced 2026-12-18 from shard `lsp_code_action_edit_emit_parse_mismatch_2026-06-16.sdn`)

- **Status:** `closed` (`bug_closure`: `fixed`, `2026-12-11`; `bugs_active`: `closed`, `2026-11-28`).
- **2026-11-28 Lane D (`work/p2-app-lib-fixes-20261128`):** exported missing `query_file_exists`/`query_file_write`/`query_process_run`/`query_dir_list`/`query_cli_get_args` in `src/app/cli/query_rich_common.spl` and fixed unescaped brace interpolation in `test/01_unit/app/lsp/code_action_wire_contract_spec.spl:84` (14/15 -> 15/15).
- Verified **36/36 PASS** across `code_action_edit_roundtrip_spec` (6/6), `code_action_wire_contract_spec` (15/15), `code_action_edit_emission_prevention_spec` (3/3), and `code_action_revision_spec` (12/12).
- `close_evidence`: `reproducer=test/01_unit/app/lsp/code_action_wire_contract_spec.spl`, `prevention=test/01_unit/app/lsp/code_action_edit_emission_prevention_spec.spl`.
