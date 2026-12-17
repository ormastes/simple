# `os.*` module-level uninitialized array `var` is unresolvable

**Status:** CLOSED 2026-12-17 (Rust Cargo unit tests, interpreter reproducer/prevention specs, and Stage-2 LLVM probe verified on linux_aarch64).
## Source-fixed in the seed 2026-11-06; verify on next seed deploy (re-confirmed 2026-11-25)

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.
Superseded 2026-11-25: the 2026-11-06 fix section below landed in the seed
source and is confirmed present at release/1.0.0 HEAD (see the dated note
at the end); closure waits only on a seed redeploy that includes it.

Filed 2026-08-02. Base `a19ce60e1d`. Engine: Rust seed (`bin/simple`), interpreter path.

## Verdict

**Compiler defect, not a module defect.** The declaration form is valid Simple
and works everywhere except the `os.*` namespace. Nothing is wrong with
`src/os/sosix/share.spl`.

**UNVERIFIED FIX.** The defect is in the Rust seed. Verifying a change there
needs a bootstrap, which this lane is forbidden to run, so no patch is applied.
Mechanism and repro below are PROVED; any proposed patch is not.

## Symptom

```
error: semantic: variable `sosix_dataset_active` not found
```

`sosix_dataset_active` **is** declared, at `src/os/sosix/share.spl:33`, and used
at lines 66, 139, 165, 166 and 209 of that same file.

## Minimal repro — 4 lines

`src/os/kernel/_bq.spl`:

```
var q_active: [bool; 64]

fn q_init():
    q_active[0] = false
```

Driver:

```
use os.kernel._bq.{q_init}

fn main():
    q_init()
    print("OK")
```

`bin/simple run` on the driver exits 1 with ``variable `q_active` not found``.

## Discriminator — PROVED

Byte-identical file content placed at different paths. This is the whole
finding: the code is not the variable, the location is.

| module path | import namespace | result |
|---|---|---|
| `src/os/kernel/_bq.spl` | `os.kernel.*` | **FAILS** |
| `src/os/sosix/_bz.spl` | `os.sosix.*` | **FAILS** |
| `src/lib/nogc_sync_mut/_bq.spl` | `std.nogc_sync_mut.*` | works |
| `src/lib/common/_bq.spl` | `std.common.*` | works |
| scratch dir outside the repo | `zmods.*` | works |

Three further axes, all under `src/os`, isolate the required shape. **All three
conditions must hold**; relax any one and it works:

| variant | result |
|---|---|
| array, **no** initializer — `var a: [bool; 64]` | **FAILS** |
| array, **with** initializer — `var a: [bool; 64] = [false; 64]` | works |
| **scalar**, no initializer — `var f: bool` | works |

So the failure requires: **`os.*` namespace + array type + no initializer.**

Refuted along the way, each by direct test: it is not the declaration form on
its own, not module-level `var` in an imported module, not the 262 KB array,
not the `while`-loop indexed assignment, not a write-only variable, not a
duplicate-symbol collision (there are none), and not the `os.kernel.*` imports
in `share.spl`.

## Where it surfaces

Emitted from the seed interpreter's indexed-assignment path,
`src/compiler_rust/compiler/src/interpreter/node_exec.rs:1208`
(``format!("variable `{}` not found", container_name)``). The container lookup
fails, so the module-level binding is absent from scope at execution time
rather than being mis-typed. A fix belongs wherever `os.*` module-level
declarations are seeded into the interpreter environment — an initialized array
and a scalar both arrive, an uninitialized array does not, which points at a
default-value synthesis step that is skipped for array types on this path.

Do **not** treat "add an initializer" as the fix. It is a workaround for a
compiler bug and would silently paper over it in 104 places.

## Blast radius — 104 declarations in 10 files

Every module-level uninitialized array `var` under `src/os/` is unresolvable.
Predicate: `^var NAME: [T; N]` with no `=`. Pin `/usr/bin/grep`.

| file | count |
|---|---|
| `src/os/kernel/ipc/message_buffer.spl` | 32 |
| `src/os/sosix/share.spl` | 21 |
| `src/os/kernel/ipc/process_queue.spl` | 13 |
| `src/os/sosix/dylib_share.spl` | 9 |
| `src/os/sosix/socket_share.spl` | 7 |
| `src/os/sosix/fd_ownership.spl` | 6 |
| `src/os/kernel/ipc/shared_dataset.spl` | 6 |
| `src/os/services/device_registry/registry.spl` | 5 |
| `src/os/kernel/interrupts/irq_routing.spl` | 3 |
| `src/os/kernel/interrupts/idt.spl` | 2 |

Element types: u64 (62), bool (15), u8 (9), u32 (8), u16 (4), i32 (2), and one
each of text, i64, `IdtEntry`, and `fn(TaskContext)`. The last two matter: a
default-synthesis fix must handle a struct element type and a function-pointer
element type, not just integers.

This is the SimpleOS kernel IPC and SOSIX layer — message buffers, process
queues, shared datasets, fd ownership, the IDT and IRQ routing. Any path
reaching these arrays fails at execution.

## How it stayed hidden

The only spec covering this code is
`test/03_system/os/os_storage_spec.spl`, which is a dead-entry-point spec: its
`os_storage_test()` is invoked by nothing, so the file exits 0 having asserted
nothing. See `doc/08_tracking/test/dead_entry_point_specs_2026-08-02.md`. The
defect was found by temporarily wiring that spec up. 104 broken declarations in
the kernel IPC layer sat behind one uninvoked function.

## Next

1. Fix the seed's `os.*` module-level array default synthesis; verify with the
   4-line repro above, which needs no bootstrap to *reproduce* even though a fix
   does to validate.
2. Re-run `os_storage_spec` wired up and confirm its 21 assertions pass.
3. Do not mass-add initializers as a substitute for the fix.


## 2026-11-06 fix (work/interp-p2-seed)
Not os-specific: any non-std import (also `app.*`) is flattened into the entry program and its
module-level `var a: [T; N]` runs through `exec_node`'s `Node::Let`, which bound nothing without
an initializer (the module evaluator, used for `std.*`, already zero-filled). `exec_node` now
binds the same zero-filled `FixedSizeArray` (shared `fixed_array_zero_element`). Struct /
fn-pointer element types still get `nil` slots (pre-existing evaluator behaviour).
Rust unit: `node_exec::uninit_fixed_array_let_tests`. Spec:
`test/01_unit/interpreter/uninit_fixed_array_module_var_spec.spl` (RED on deployed seed, GREEN on
test-only seed). Verify on next seed deploy.

## Verification 2026-11-25 (work/p2w4-ak-20261125, release/1.0.0)

The 2026-11-06 fix is confirmed present in the seed source at release/1.0.0
HEAD:

- `src/compiler_rust/compiler/src/interpreter/node_exec.rs:333` defines
  `fixed_array_zero_element`, and line 370 binds the zero-filled
  `FixedSizeArray` for an initializer-less fixed-array `let`/`var` — the
  exact gap this bug isolated (module evaluator zero-filled; `exec_node`
  bound nothing).
- The regression spec exists:
  `test/01_unit/interpreter/uninit_fixed_array_module_var_spec.spl`.
- Execution limit: the deployed tracked seed (`bin/simple.exe`, Rust
  v1.0.0-rc.1) predates the fix, so the spec is expected RED on it (as the
  fix section itself records: "RED on deployed seed, GREEN on test-only
  seed"); this lane is forbidden from rebuilding or redeploying the seed.
  Additionally `bin/simple.exe test` is repo-wide blocked at this HEAD by
  the `@representation_boundary`/pinned-seed inconsistency, so no spec run
  was attempted. Verification is by source inspection; closure waits on the
  next sanctioned seed deploy, at which point the spec should flip GREEN
  with no further source change.

## Verification Update (2026-12-17, `carbon-p2w3-verify`, `linux_aarch64`)

- `CODE_SHA`: `003ff180198b623847df63e157525f67b35623f1`
- Rust Cargo `--lib`: `uninit_fixed_array_let_tests` `2/2 PASS`.
- Interpreter (`simple-seed-tip` & `bin/local/simple`, `--no-session-daemon --mode=interpreter`):
  - `test/01_unit/interpreter/uninit_fixed_array_module_var_spec.spl`: `2/2 PASS`
  - `test/01_unit/interpreter/uninit_fixed_array_module_var_prevention_spec.spl`: `2/2 PASS`
- Probe `os._p2w3_b8_probe_mod` (`b8_before=0 b8_after=77`, `exit=0`) passed across `simple-seed-tip` JIT, `simple-seed-tip` interpreter, and Stage-2 `9320c88e` ARM64 LLVM native build (`/tmp/carbon-nb-p2w3/b8_llvm`).
- Closed with Tracking v2 §9/§10 receipts.
