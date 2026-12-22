# An integer in the closure slot is jumped to

Status: closed (fixed in both owners; verified 2026-12-22 in Wave 3 Lane 15). Linux aarch64, 2026-12-22.

`rt_thread_spawn_isolated_with_args(1000003 << 3, 8, 8)` kills the process with
SIGBUS (signal 7). Both owners do it: `spl_worker_callable`
(`src/runtime/runtime_thread.c:1009`) and `native_callable` (`executor.rs`).

Under kind VALUE an int-tagged word decodes to `word >> 3`. When that payload is at
least 4096 and not 8-aligned, it is taken as an odd code entry without checking
that it is code. The branch cannot simply be deleted: JIT code is not inside a
`PT_LOAD` segment, so `rt_native_address_is_code` answers no for it.

An 8-aligned integer payload is a second case, by reading only: off Windows it is
dereferenced as a record, because there is no fault-free readability probe.

Expected: spawn returns 0. A correct Simple program cannot reach this through the
typed API; it needs a wrong value passed to the raw extern.

## C owner fix (2026-12-22, `714aa1d3b0236eadac17c3a318ce33fbe36a11a3`)

`spl_worker_callable` accepts a payload only when it is code, or a readable two-word
record whose first word is code. Everything else makes spawn return 0. Three places
were unchecked: an unaligned payload was the entry, an aligned one was dereferenced
without a readability test off Windows, and a record's first word was jumped to when
it was at least 4096. Registered closures, bare code addresses and the legacy
`(0, closure)` order take the same path as before.

How each host tells code from data:

| Host | Code | Readable record |
|---|---|---|
| Linux | ELF segments, then `/proc/self/maps` (JIT) | ELF segments, `process_vm_readv`, then `/proc/self/maps` |
| Windows | `VirtualQuery` (sees JIT) | `VirtualQuery` |
| Darwin | `mach_vm_region_recurse` (sees JIT) | `mach_vm_read_overwrite` |
| FreeBSD, NetBSD, OpenBSD | ELF segments only; **cannot tell JIT from data** | **no probe** |

Where the host cannot tell, the old behaviour stays, because refusing would break valid
JIT code and records: the BSDs, and Linux when `/proc/self/maps` cannot be opened
(no `/proc`, a sandbox, no free descriptor). There an integer can still crash.

No host can reject an integer that happens to equal the address of real code or of a
record of code. Generated code passed as a bare word under kind VALUE is still not
accepted on Linux (it needs `<< 3` or kind ADDRESS); spawn returns 0.

**Evidence** (Linux aarch64, clang 23.1.8; closure-slot cases of
`rt_thread_raw_worker_arg_selfcheck`, each in a child process):

| Run | Before | After |
|---|---|---|
| closure-slot cases | 44 of 51 failed: 43 died of SIGBUS or SIGSEGV, 1 valid JIT entry refused | 0 of 52 failed |
| 200 processes, one seed each | - | 262,200 checks, 0 failed |
| TSan, ASan (seeds 1..4) | - | 4,982 checks each, 0 failed, no report |

The 52nd case (a record while no descriptor is free) was added after the "before" run.
Cost, one run on a loaded host: spawn plus join of a heap record went from 24 to 37 us.
Bare code addresses and registered closures do not reach the new probe.

**Cheaper record probe (`78f5d301cae79fa8a2fa4d2eeeac912805872de0`).** Whether a record is readable is now one
`process_vm_readv` on the own process; `/proc/self/maps` is the fallback when a seccomp
filter forbids it, and decides whether an address is executable. Pages it found executable
are remembered while they stay readable. Spawn from a record, best of 200, in us:

| Extra mappings | compiled entry, before | after | JIT entry, before | after | JIT entry, first spawn after |
|---|---|---|---|---|---|
| 0 | 15 | 5 | 32 | 6 | 58 |
| 1,000 | 282 | 11 | 562 | 12 | 496 |
| 30,000 | 8,773 | 11 | 17,606 | 12 | 9,574 |

The first spawn from each JIT page still walks the maps. A page that was unmapped and
then reused for data passes as code until its table entry is replaced.

## Rust owner fix (`a2c5a16a56a97497441438aef772f8b756c65259`)

`native_callable` (`executor.rs`) now applies the same rule with the same probes, for
all four spawn forms, the limited ones included. On the new
`executor_callable_tests.rs` the old code died of SIGBUS or SIGSEGV in 3 of 3 tests;
now 3 of 3 pass. They cover integers, data addresses, records of either, heap handles
that are not closures, generated code and its neighbouring pages, and real workers
while `/proc/self/maps` cannot be opened.

Measured on the commit before the rebase, with an identical patch.

Unlike C it does not remember code pages, so every spawn of generated code that is not
a registered closure walks `/proc/self/maps`. JIT closures are registered and never do.
Measured in review in a process with 31,039 mappings: 11 ms to spawn from a record of
JIT code, 129 us from a compiled entry. C needs about 12 us for the JIT case after the
first spawn from a page (table above, 30,000 mappings).

**Same defect in the pool.** Fixed separately with the same check, now shared as
`spl_native_callable_shape`: [pool_submit_integer_callable_crash_2026-12-22](pool_submit_integer_callable_crash_2026-12-22.md).

**Not verified:** the Rust Darwin and Windows branches were not compiled. For C, Windows was compiled against llvm-mingw headers (x86_64 and aarch64)
but not run. The Darwin branch was only read, there is no SDK here; on
arm64e a signed code pointer would probably be refused, because only the top byte is
stripped before the lookup. FreeBSD was
syntax-checked. No x86_64 Linux or board run.

## Closure

Closed `fixed` on 2026-12-22 (Wave 3 Lane 15, `source_sha=74429d68da761606c3f342959f78ca95ace33d47`, PR `#19667`):

- `cargo test -p simple-runtime --lib -- executor linux_seccomp_filter_applies_to_existing_threads`: 59/59 PASS (`rc=0`).
- `sh scripts/check/check-rt-thread-owner-contract.shs`: PASS (`closure slot: checked=52 failed=0`, `rt_thread_raw_worker_arg_selfcheck: ok seeds=1..4 checked=4983 failed=0`).
- `test/01_unit/lib/nogc_async_mut/isolated_thread_spawn_barrier_spec.spl`: 2/2 PASS.
- `test/01_unit/runtime/isolated_thread_closure_slot_guard_prevention_spec.spl`: 2/2 PASS.
- Evidence: `doc/08_tracking/evidence/vp_close_wave3_lane15_2026-12-22.md`.
