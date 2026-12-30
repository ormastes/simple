# `# @deprecated:` is a comment: no tool emits the warning the 1.x policy asks for

Status: OPEN (feature). Found 2026-12-24 while marking the FTP facades.

`doc/07_guide/release/simple_1_x_compatibility_policy.md` 2.2: a deliberately
deprecated API "must emit an edition-tracked warning for at least one full
minor release" before it may be denied. The only form in the tree is a comment
line, `# @deprecated: <what to use>` (for example
`src/lib/gc_async_mut/game2d/sprite.spl:1`, `src/lib/nogc_sync_mut/sffi/cli.spl:35`).
No lint rule and no compiler pass reads it (`src/compiler/90.tools/lint`,
`src/app/lint`, `src/compiler/30.hir`: no match for `@deprecated`).

So a mark starts no deprecation window. Marked on 2026-12-24 and waiting for
this: `std.nogc_sync_mut.io.ftp_sffi`, `std.nogc_async_mut.io.ftp_sffi`,
`std.gc_async_mut.io.ftp_ffi`, `std.gc_async_mut.io.ftp_sffi`,
`std.nogc_sync_mut.ftp_utils`, `std.nogc_async_mut.ftp_utils`.

Wanted: a warning with a rule id when a module or item carrying the mark is
imported, in `simple check` and the lint, and a place where the edition that
introduced the mark is recorded.
