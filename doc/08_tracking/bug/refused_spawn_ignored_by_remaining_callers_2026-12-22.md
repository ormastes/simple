# Six callers ignore a refused thread spawn

Status: open, partly fixed. Fix: `9a71bf416377538352014ad1db37bd9e2449ae42`.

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
| `src/compiler_rust/lib/std/src/tooling/testing/parallel.spl` | takes the nil join as a test result | open, does not load |

`property/runner.spl` still has the old `module std...:` syntax ("expected expression,
found Dot" at 4:11) and `testing/parallel.spl` imports `units.size`, which does not
resolve. Neither can run, so no test can show a fix. They need porting or deleting first.

`infra/parallel.spl` did not load either: it pushed to immutable lists. It now joins its workers and runs a refused chunk itself. The isolated spawn
in `concurrency/threads.spl` cast the closure to an integer, which the interpreter
rejects; it now passes the closure. Its other functions are still not `pub`: `simple run`
refuses an outside caller, the test runner only warns. Making them public adds 23 bare
primitives to the public API, which `push-primitive-api-added` blocks.

## Related: Electron and Tauri

With only the writer refused, shutdown joined a reader blocked on stdin.
`start_ipc_threads` (`src/app/ui.ipc/async_handler.spl`) starts the writer first and never
starts the reader without it.

## Evidence

Interpreter on linux-aarch64, Rust seed:

- `test/01_unit/lib/seed_std/infra_parallel_refused_spawn_spec.spl`: 4/4. Without the handle
  check the refused chunk fails; the old module does not load.
- `test/01_unit/app/ui/ipc_threads_refused_spawn_spec.spl`: 2/2; 0/2 with the reader first.
- Both shells rendered and exited 0 on a quit message on stdin (entry points made public for
  that run only).

The specs pass a constructed handle 0. A real refusal was seen too: the seed's JIT refuses
an isolated spawn whose argument is an array (`isolated_thread_args_drop_arrays_structs_2026-11-16`),
so there `infra/parallel.spl` runs every chunk itself, one after another. A JIT probe of its
four main functions (made public for that run) gave the right results. **Not verified:** ahead-of-time native code.

## Done when

The three frozen callers check the handle in their own repositories, and the two modules
that do not load are ported with the check or deleted.
