# Six callers ignore a refused thread spawn

Status: blocked (simple_make.spl fixed; 2 simple-office callers and unparseable property/runner.spl remain). Fix: `ac60ea9773ab823f5eb1b80c222ddd39cdfa28c8`,
`9535888369ad6d64f3bb067c4f3fd58295cb4d4c`, `3ab15e0d510c0a805b1bd6d321eb34cb1c37accc`.

A refused spawn returns handle 0 and never runs the closure. These callers did not
look at the handle. "Frozen" means listed in `config/check/frozen_migrated_sources.sdn`;
those are fixed in their own repository.

| Caller | On a refused spawn | State |
|---|---|---|
| `src/app/office/sheets/calc_session_host.spl` | no keyboard input, no message | open, frozen (simple-office) |
| `src/app/office/sheets/calc_access_session_host.spl` | same | open, frozen (simple-office) |
| `src/os/port/build_tools/simple_make.spl` | the target counts as built | open, frozen (simple-os) |
| `src/compiler_rust/lib/std/src/infra/parallel.spl` | waited forever for a result | fixed |
| `src/compiler_rust/lib/std/src/spec/property/runner.spl` | returns the nil join as the result | open, does not parse |
| `src/compiler_rust/lib/std/src/tooling/testing/parallel.spl` | took the nil join as a test result | fixed (thread path) |

`property/runner.spl` still has the old `module std...:` syntax ("expected expression,
found Dot" at 4:11, interpreter and JIT), so no test can show a fix. It needs porting or
deleting first.

`testing/parallel.spl` loads in the interpreter; only the JIT fails on its import of
`units.size`. Its thread path could not run: an extern was declared inside a method, and
`aggregate_results` and the methods after it were nested in a helper function. Both are
repaired and a refused suite now runs in the caller. The process and actor paths were not
touched or tested.

`infra/parallel.spl` did not load either: it pushed to immutable lists. It now joins its
workers and runs a refused chunk itself. The isolated spawn in `concurrency/threads.spl`
cast the closure to an integer, which the interpreter rejects; it now passes the closure.
Its four main functions are now `pub` with `@allow(primitive_api)`; the others stay private.

## Related: Electron and Tauri

With only the writer refused, shutdown joined a reader blocked on stdin.
`start_ipc_threads` (`src/app/ui.ipc/async_handler.spl`) starts the writer first and never
starts the reader without it.

## Evidence

Interpreter on linux-aarch64, Rust seed:

- `test/01_unit/lib/seed_std/infra_parallel_refused_spawn_spec.spl`: 5/5. Without the handle
  check the refused chunk fails; the old module does not load. One case runs the JIT.
- `test/01_unit/lib/seed_std/testing_parallel_refused_spawn_spec.spl`: 2/2, 0/2 before.
- `test/01_unit/app/ui/ipc_threads_refused_spawn_spec.spl`: 2/2; 0/2 with the reader first.
- Both shells rendered and exited 0 on a quit message on stdin (entry points made public for
  that run only).

The specs pass a constructed handle 0. A real refusal was seen too: the seed's JIT refuses
an isolated spawn whose argument is an array (`isolated_thread_args_drop_arrays_structs_2026-11-16`),
so there `infra/parallel.spl` runs every chunk itself, one after another. The first version
of the fix gave wrong results in the JIT, where the free `len(items)` of 40 items was 5; an
early probe with 8 items missed it. With `items.len()` a sweep of 5 sizes by 5 thread counts
has 0 errors (850 before). **Not verified:** ahead-of-time native code.

## Done when

The three frozen callers check the handle in their own repositories, and `property/runner.spl` is
ported with the check or deleted.
