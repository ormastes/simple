# An integer in the closure slot is jumped to

Status: C owner fixed, verification pending; Rust owner open (P3). Linux aarch64, 2026-12-22.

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
| Linux | ELF segments, then `/proc/self/maps` (JIT) | `/proc/self/maps` |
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

**Rust owner, not changed here.** `native_callable` still jumps to an unaligned
payload, `native_words_readable` answers "unknown" off Windows, and a record's entry is
only compared with 4096. So for these words C returns 0 and Rust crashes.

**Same defect in the pool.** `rt_pool_state_try_submit_i64_v1(pool, 1000003 << 3, 1)`
dies of SIGSEGV: `rt_pool_resolve_scalar_callable_v1`
(`src/runtime/rt_native_code_probe_private.h`) dereferences the payload unchecked.
Not fixed here and has no row yet.

**Not verified:** Windows was compiled against llvm-mingw headers (x86_64 and aarch64)
but not run. The Darwin branch was only read, there is no SDK here. FreeBSD was
syntax-checked. No x86_64 Linux or board run.
