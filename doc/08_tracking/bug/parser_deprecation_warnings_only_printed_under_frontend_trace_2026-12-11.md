# Parser warnings reach users only under frontend trace

**Status:** OPEN (P3) — projected from `bug_db.sdn` status `open` on 2026-12-11; this record had no Status line.
## Open 2026-12-11 (P3, UX decision), found in Fable review of #15977

`parser_warn` (`src/compiler/10.frontend/core/parser.spl`) appends to
`par_state.par_warnings`. It prints only when `frontend_compiler_trace_enabled()`
is on. No driver path shows `parser_warnings_get()` in a normal run, so the `[T]`
generic deprecation and LOG001 are invisible to users. The Rust seed shows its
`ErrorHint` warnings.

Whether and how to surface them (driver diagnostics, a `-W` flag, lint) is an
owner decision. That belongs to the driver that calls `parse_module`, not the
parser.
