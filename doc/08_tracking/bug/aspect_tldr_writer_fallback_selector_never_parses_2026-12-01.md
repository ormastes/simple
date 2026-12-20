# Aspect TLDR writer: the match-everything fallback selector never parses

**Found:** 2026-12-01, while adding unit coverage for
`src/compiler/80.driver/cache/aspect_tldr_section_writer_v1.spl`.
**Status:** open. Not fixed in the coverage change: it needs an owner decision on the selector language.
**Severity:** low. The result is conservative (extra rebuilds), never a missed rebuild.

## Symptom

`_aspect_tldr_snapshot_eval_v1` builds the pointcut shard from the first
`aspect-decl|` row's selector, and falls back to the text `execution(*)` when no
declaration row exists (a directory that has `join-point|` sections only).

`pointcut_selector_parse_v1("execution(*)")` is `supported = false`:
`_parse_atom` in `src/compiler/00.common/cache_contract/aspect_match_shard_v1.spl`
(the `execution` branch) accepts `name` and `name*` only, because `_is_ident` rejects
the empty prefix before the `*`. `test/01_unit/compiler/aop/aspect_match_shard_v1_spec.spl`
pins `execution(*)` as REJECTED.

So the shard of such a directory is never complete, the persisted baseline in
`pointcuts.tldr` says `complete=0`, and
`aspect_tldr_pointcut_changes_from_dir_v1` reports an inexact change. The
planner then treats every member file of the directory as affected
(`pointcut_affected_files_v1`, inexact branch) instead of computing a delta.
The fallback is dead as a match-everything selector: it never matches anything
and only marks the directory incomplete.

## Why it is not fixed here

Making `*` / `execution(*)` parse as match-all changes the selector language
for real `@advice` declarations (`@advice(forward, execution(*))` would weave
every forward join point), and the rejection is currently pinned on purpose
(fail closed). That is a language decision, not a coverage fix.

## Options

1. Keep the parser; make the writer's no-declaration fallback a selector that
   parses and matches nothing intended, so a directory without declarations has
   a complete, empty shard.
2. Accept a bare `*` as match-all in `_parse_atom`, update the shard spec and the
   decision inventory, and flip the writer spec oracle to `complete=1`.

## Evidence

`test/01_unit/compiler/aop/aspect_tldr_pointcut_io_v1_spec.spl`, scenario
"a directory with one kind of section is incomplete", pins the current
behaviour (`complete=0` for a join-point-only directory) as observed, not as
intended. Flip it when this is fixed.

Also unexplained and unchecked: `@advice(forward, submit and)` yields a
complete shard, so the parser appears to accept that text.
