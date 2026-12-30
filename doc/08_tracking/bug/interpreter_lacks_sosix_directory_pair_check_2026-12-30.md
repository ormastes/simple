# The interpreter has no rt_sosix_directory_pair_check_v1

- **Id:** interpreter_lacks_sosix_directory_pair_check_2026-12-30
- **Severity:** P2
- **Status:** closed (2026-12-30, linux-x86_64)

`std.nogc_sync_mut.io.directory_roots_v1` calls `rt_sosix_directory_pair_check_v1`. The C runtime has it, the interpreter's extern
table does not, so an interpreted program stops with "unknown extern function: rt_sosix_directory_pair_check_v1".

Effect on tests: "keeps one immutable winner under competing publishers and reparses corruption" in
`test/01_unit/compiler/frontend/frontend_shared_parse_cas_v1_spec.spl` fails in the interpreter at its first store (on release/1.0.0 at c1654610edda too).
All later assertions of that example, including the one for a lost `.u006` sidecar (#22410), do not run there. That
behaviour is proved by a native probe only: republish failed with u006-winner-mismatch before the repair, and after it
succeeds and loads one conflict.

Repair: register the extern for the interpreter with the same result as the C runtime, then the example runs.
