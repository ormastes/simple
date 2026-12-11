# `[T]` deprecation dedupe keyed on message text

**Status:** FIXED — projected from `bug_db.sdn` status `fixed` on 2026-12-11; this record had no Status line.
## Fixed 2026-12-11 (P4), found in Fable review of #15977

`parser_warn_bracket_generic` suppressed a repeat only on identical text. An
impl header reads its leading type twice: the target walk names it `Conv`, and
the trait re-read names it `a.Conv`. So `impl a.Conv[i64] for Box[i64]` warned
twice for the trait.

**Fix:** the dedupe keys on the `line L:C: Deprecated syntax for ` prefix. It
scans only the current file's warnings, from `ParserState.par_warnings_file_start`, which
`parser_init_with_path` and `parser_warnings_clear` reset to 0 and `parse_module_file` sets to the
appended file's first index. Positions restart at 1:1 per appended file, so
an earlier file's warning must not hide a later one (found in the Fable review
of the first fix).

Reproducer: `test/01_unit/compiler/10.frontend/parser_bracket_generic_deprecation_spec.spl`.
Prevention: `test/01_unit/compiler/10.frontend/parser_bracket_generic_warning_position_dedupe_spec.spl`.

The index is a `ParserState` field, not a module global, so
`parser_state_take`/`parser_state_install` carry it with the warnings it indexes
(Fable review of `4e4155fd7cd`).

The field is part of the flat parser-state codec, so `FLAT_POOL_CODEC_VERSION`
moved to `spl-flatpool-v20-parser-warnings-file-start-v1`. Without the bump, an
old v19 cache entry was not reliably a miss: it could realign (an `extend` with
zero ctors puts its count 0 into the new slot) and restore with shifted pools.
Old entries are now refused by their v19 label (Fable review of `fd213d08264`).
