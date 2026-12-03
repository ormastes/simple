# app Layer Expert

## Role

Maintain process knowledge for the `app` layer: owned source, architecture links, expected tests, and boundary rules. Use this skill when a task changes `src/app` or depends on its public behavior.

## Pipeline Links

- [research](../skill_command/skills/pipe/research/skill.md)
- [design](../skill_command/skills/pipe/design/skill.md)
- [impl](../skill_command/skills/pipe/impl/skill.md)
- [verify](../skill_command/skills/pipe/verify/skill.md)
- [release](../skill_command/skills/pipe/release/skill.md)

## Layer Links

- [Source](../../../src/app/)
- [Architecture index](../../04_architecture/README.md)
- [Architecture modules](../../04_architecture/architecture_modules.md)
- [Design docs](../../05_design/)
- [Specs](../../06_spec/)
- [debug_profile feature wiki](../../feature_expert/debug_profile/skill.md) — `src/app/cli_debug/` evidence bundle writer + reader (`simple debug write` / `inspect`); CLI acceptance is hand-verified only, see `todo_db.sdn` row 0

## Landmines

- **`e274cd33719` ("merge all share-history worktree branches into main") is a stale-snapshot clobber that deleted live, still-imported code across many `src/app` lanes** (2026-09-06). Known repaired: `src/app/llm_dashboard/data/types.spl` (104-line stub -> 383 lines, 30 exports incl. `LLMStatus`, `631209209f1`) and the llm_caret spec preambles (`2796fe9a93c`); ~27 more llm_dashboard files are still regressed. For any "symbol not found" that obviously ought to exist, run `git show e274cd33719^:<file>` FIRST and restore rather than re-implement.
- A smoke test that shells to `bin/simple run` is a false green on this repo: `bin/simple` is the bootstrap seed with no `run`, and `| cat` swallows the exit status. Use `SIMPLE_BINARY` with the bootstrap seed as default, capture stderr, read `$?` directly — model: `test/03_system/tools/llm_dashboard_tui_smoke.spl`.

## Update Rule

When project work changes this layer's public contract, source ownership, tests, architecture, or verification requirements, update this skill with current links and handoff notes.

Template: [layer_skill.md](../../template/layer_skill.md)

## Session update 2026-09-06 — the silent-rewind merge class

**A PR built on a stale snapshot can DELETE landed work while merging cleanly.**
This is not a conflict and no tool warns about it: `git merge-tree` reports no
conflict, CI is green, and the diff looks like an addition because the deletions
are in a file the author never opened. It bit four PRs in one day. Under the
parallel-agent load this repo runs, any branch cut more than a few hours ago is
a candidate.

The victims are the *shared append-only meta files* several lanes all touch —
registries, manifests and gate ledgers such as
`doc/00_llm_process/knowledge_registry.sdn`,
`doc/00_llm_process/llm_process_manifest.sdn` and
`config/check/must_check_gates.sdn`. Every lane appends a row; a snapshot taken
before three other lanes appended theirs silently removes all three.

### Detection — run this before every push

```sh
git diff origin/main..HEAD -- <shared meta file> | grep -c '^-[^-]'
```

Must print `0`. `^-[^-]` skips the `---` file header, so the count is real
removed lines. A non-zero count on an append-only file is a rewind: rebase onto
`origin/main` and re-apply your row, never force the snapshot through.

Caveat: this idiom is only valid for files that are genuinely append-only.
On a file where lines legitimately change, a removed line is normal and you must
read the diff instead of counting it.

Same family, already recorded:
[aspect_dynload_facet_implementation_deleted_by_merge_restore_2026-09-05.md](../../../08_tracking/bug/aspect_dynload_facet_implementation_deleted_by_merge_restore_2026-09-05.md),
[sffi_authority_group2_stale_snapshot_clobber_2026-09-02.md](../../../08_tracking/bug/sffi_authority_group2_stale_snapshot_clobber_2026-09-02.md),
[share_history_merge_landed_consumers_without_their_api_2026-09-01.md](../../../08_tracking/bug/share_history_merge_landed_consumers_without_their_api_2026-09-01.md).
The push-side protocol this implements is `.claude/rules/vcs.md` § "Sync must
never clobber (anti-revert protocol)"; the PR-landing mechanics are in
`.claude/skills/spipe.md` § "Landing a PR here".

## A CLI entry's `--help` costs its whole import closure (2026-09-13)

A `src/app/cli/*_entry.spl` resolves every top-level `use` before `main()` runs,
so the help branch inside `main()` is reached only after the implementation
closure has loaded: `simple lint --help` cost 533 `.spl` opens / 9.4 s and
`simple test --help` 10,151 / 74 s before printing `Error: unknown option:
--help`. Nothing written INSIDE the entry fixes this on the seed — the JIT lane
flattens the whole import closure before codegen, so a `use lazy` that the
entry names anywhere (the help branch included) is loaded eagerly (only one its
importer never names is deferred, since 2026-12-03), and a function-local
`use` becomes an unresolved external that de-JITs the module.

What works is choosing a DIFFERENT entry for a help request, in the dispatcher,
the way the driver already selects among the three `test` runners by args:
`src/app/cli/tool_help.spl` (text + predicates, zero imports) behind
`tool_help_entry.spl` (two leaf imports) — 8 opens, ~100 ms. Both dispatchers
must route identically (`driver/src/main.rs` and `src/app/cli/dispatch.spl`),
and a new `app_path` MUST be added to `dispatch_to_simple_app`'s allowlist or
dispatch returns None and the driver reports "pure-Simple tool unavailable".
Record: [subcommand_help_loads_implementation_closure_2026-09-12.md](../../../08_tracking/bug/subcommand_help_loads_implementation_closure_2026-09-12.md).

Two traps met while pinning it:

- **`{...}` inside a Simple string literal interpolates.** A spec asserting
  `to_contain("use app.cli.tool_help.{tool_help_entry_for}")` evaluated the name
  instead of matching it; a sibling literal died with `variable get_cli_args not
  found`. Match import groups with brace-free substrings.
- **A spec that shells out to `simple test` measures nothing.** The nested run
  sees `SIMPLE_TEST_DEPTH >= 1` and refuses, so an open-count budget PASSES
  vacuously on a handful of opens. `unset SIMPLE_TEST_DEPTH` before measuring,
  and assert on the printed content as well as the count.

## Windows MCP protocol boundary (2026-10-25)

Treat MCP stdout as a checked UTF-8 byte transport. The POSIX-only SOSIX console
gate rejects Windows before the first response; admitting the whole platform
globally would also qualify unrelated text surfaces without evidence. The LSP
MCP repair uses the existing codec and descriptor-write owner and is verified
only for the recorded LLVM stdio exchanges. See the
[design and remaining owner failures](../../../05_design/lsp_mcp_windows_byte_transport.md).
The T32 startup facade is not the actual MCP server. Native linking and help
output alone do not prove protocol service or working code-intelligence tools.

## Shared main-MCP wire leaf (2026-10-25)

The main MCP entry consumes `app.protocol.wire_stdout`. Its recorded LLVM JSONL,
framed exchanges and actual multilingual Markdown read pass. LSP migration to
that shared leaf is pending its exhausted repair budget and wider qualification;
do not claim both apps share the implementation yet. Inventory rows are plans,
not executed examples.
