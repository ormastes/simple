# `ipc_wire.spl` is orphaned; the canonical syscall-21 dest-buffer recv ABI never landed

- **Filed:** 2026-09-06
- **Area:** os / kernel / ipc
- **Status:** OPEN 2026-11-11 (lane ne12) — core debt unchanged (codec still zero-importer, syscall 21 still returns a materialized kernel pointer, no dest-buffer ABI); unblock conditions 1 and 2 now met (missing symbols defined); guard spec currently load-blocked by the routed VirtMemManager tri-def live defect
- **Base examined:** `origin/main` @ `4699194f81e`
- **Guarding spec:** `test/01_unit/os/kernel/ipc/ipc_wire_transfer_spec.spl`
  (16 cases, 16 passed under the Sep-5 bootstrap seed)

## Summary

`src/os/kernel/ipc/ipc_wire.spl` ships a complete, correct, well-documented
envelope codec and ring-3 pointer policy, and **nothing under `src/` imports
it**. The syscall and client halves that its header comment describes as its
consumers do not read it, and the canonical receive ABI those consumers were
supposed to grow was never written. The codec is therefore dead code that
happens to be right; this record is the ratchet that says so out loud rather
than letting a green spec imply a live data path.

## Evidence

### `ipc_wire.spl` has zero importers

```
grep -rn "ipc_wire" src --include='*.spl' | grep -v "^src/os/kernel/ipc/ipc_wire.spl"
```
returns nothing. `src/os/kernel/ipc/syscall_ipc.spl` does not import it. The
only other mention in the tree is by name, in
`test/01_unit/os/services/vfs/vfs_ipc_wire_spec.spl`.

### The canonical syscall-21 dest-buffer ABI does not exist

A 434-line, 30-case spec at the same path as the new spec was added in
`d13c3636740` (2026-08-30) and deliberately deleted in `f91b3a48702`
(2026-08-31, "drop two stray specs") because 21 of its 30 cases failed. It
imported, from `os.kernel.ipc.syscall_ipc`:

- `ipc_decode_send_args`, `ipc_decode_recv_args`
- `ipc_check_user_read`, `ipc_check_user_write`

and, from `IpcManager`: `create_named_port`, `send_with_payload`, `recv_wire`,
`queued_message_count`, `queued_owned_payload_bytes`. **None of those nine
symbols exists anywhere on origin**; `git log -S ipc_decode_recv_args -- src/`
finds no commit. `d13c3636740` is retained as the *design reference* for the
intended contract, not as a claim that it shipped.

What origin actually implements for syscall 21 is
`_handle_ipc_recv_state` (`src/os/kernel/ipc/syscall_ipc.spl:144`): args are
`arg0 = port`, `arg1 = timeout`, and on delivery it returns
`_ipc_materialize_received(header, payload)` — a **kernel virtual address** of
a materialized envelope, not a count of bytes written into a ring-3 buffer.
`a3`/`a4` are unused. The intended `a3 == 0 && a4 == 0 && a2 >= 32` legacy
discrimination has nothing to discriminate.

Related but distinct, and stated so the deferral is not overclaimed: syscalls
**132/133** (`_handle_ipc_send_owned_v1_state` /
`_handle_ipc_recv_owned_v1_state`) *do* implement a dest-buffer form
(`arg2` = user pointer, `arg3` = capacity, EFAULT on a null pointer, EMSGSIZE
below 32 bytes). They have their own spec,
`test/01_unit/os/kernel/ipc/ipc_owned_syscall_v1_spec.spl` — which is itself
`outcome=ERROR executed=0` on this base, see below. The deferred contract in
this record is specifically syscall **21**.

### `IpcManager.send_owned`'s success path calls an undefined function

`src/os/kernel/ipc/ipc.spl:353` calls `_copy_owned_payload(payload)`. That
function is **defined nowhere in `src/`** — the call site is the only
occurrence in the tree, and `git log -S 'fn _copy_owned_payload' --all -- src/`
finds no commit that ever added a definition. Every `send_owned` that passes
its preconditions dies:

```
✗ round trips a payload
  semantic: function `_copy_owned_payload` not found
```

Consequence: the manager-level send→recv payload round trip cannot be
guarded. The new spec therefore covers only `send_owned`'s **rejection**
paths (`-4` over-page payload, `-1` unknown destination), which return before
reaching line 353.

### `OwnedIpcReceiveStatus` / `OwnedIpcReceiveResult` are referenced but never defined

`src/os/kernel/ipc/ipc.spl` uses `OwnedIpcReceiveStatus.<variant>` and
constructs `OwnedIpcReceiveResult(...)`; `src/os/kernel/ipc/syscall_ipc.spl:7`
imports `OwnedIpcReceiveStatus` from `os.kernel.types.ipc_types`. That module
is 35 lines and defines `IpcPort`, `IpcEndpoint`, `IpcMessage` and `IpcFlags`
only. Neither name is defined anywhere under `src/`. The seed tolerates the
import rather than failing it, which is how this stayed invisible.

### Every scenario needing the syscall/scheduler closure is unloadable on this base

Importing `os.kernel.ipc.syscall_ipc` and `os.kernel.scheduler.scheduler`
aborts the whole file before any example runs:

```
error[E1002]: function `sosix_fs_kernel_uninstalled_positioned_state_v1` not found
  = help: check the function name or import the module that defines it
SPEC FILE VERDICT: ... outcome=ERROR declared>=2 executed=0 passed=0 failed=0
```

The symbol is imported at `src/os/kernel/abi/syscall_shim_positioned.spl:21`
from `os.sosix.fs.kernel_positioned_dispatch_v1`; that module exists and does
not define it. This is **pre-existing and not caused by the new spec** — the
already-tracked `ipc_owned_syscall_v1_spec.spl` fails identically on the same
base (`outcome=ERROR declared>=8 executed=0`). The tip `4699194f81e` is PR
#388 "sosix-runtime-unification", merged 2026-09-06, which is the first place
to look.

Because of this, the two planned hosted syscall-21 scenarios (non-blocking
`EAGAIN` on an empty port; `-1` on a missing port) are **not shipped**. A spec
file that is `executed=0` guards nothing, so they were dropped rather than
left permanently red.

### Enum-to-integer casts all yield 0 on this lane

Probed directly under the Sep-5 seed:

```
CapTransfer as u32 = 0
Sync as u32 = 0
```

`IpcFlags` declares `Sync, Async, CapTransfer, Reply`, so `CapTransfer as u32`
should be 2. Because `send_owned` guards with
`header.flags == (IpcFlags.CapTransfer as u32)` (`ipc.spl:329`), **every
message with `flags == 0` is rejected as `-7`
(`IPC_OWNED_CAPABILITY_UNSUPPORTED`)** on this lane — an undocumented,
silently over-broad refusal. A sender must set a non-zero flags word (e.g.
`IPC_WIRE_V1_FLAG`) to get past it, which is the accident that makes the new
spec's `-1` unknown-destination case reachable at all.

## What is guarded now

`test/01_unit/os/kernel/ipc/ipc_wire_transfer_spec.spl`, 16 cases, all green:

- the 32-byte header byte layout at +0/+8/+16/+20/+24/+28/+32, little-endian,
  including the two offsets the ring-3 client reads (`msg+24`, `msg+32`);
- header-only envelopes, and truncation of an over-page payload to
  `IPC_WIRE_CAPACITY` with a `payload_len` that cannot over-promise;
- fail-closed out-of-range behaviour of `ipc_wire_read_u32` / `_u64`;
- extreme-scalar round trip (u64 max port, u32 max method/flags);
- the compositor method lift out of the first payload word;
- mutual consistency of the geometry constants;
- the full `ipc_user_range_check` policy: null/low-page, kernel-half,
  end-of-range, wraparound, the length band, and the zero-length
  short-circuit, including both inclusive/exclusive boundaries;
- `send_owned`'s `-4` and `-1` rejections.

## Unblock condition

1. Define `_copy_owned_payload`, `OwnedIpcReceiveStatus` and
   `OwnedIpcReceiveResult`, so `IpcManager.send_owned`/`recv_owned` can
   execute end to end.
2. Repair `sosix_fs_kernel_uninstalled_positioned_state_v1` so the kernel
   syscall closure loads; then restore the two syscall-21 scenarios here and
   un-red `ipc_owned_syscall_v1_spec.spl`.
3. Wire `ipc_wire_encode` and `ipc_user_range_check` into
   `src/os/kernel/ipc/syscall_ipc.spl` and into the ring-3 client
   `examples/09_embedded/simpleos_remote_gui/remote_window_runtime.c`, so the
   codec becomes the single encoder rather than a second, unused one.
4. Only then is the canonical syscall-21 dest-buffer ABI assertable. Do not
   assert it before the code exists.

## Explicitly not done

Resurrecting the deleted 434-line spec, or implementing the nine missing
symbols to make it pass. `f91b3a48702` refused exactly that, and doing it
under a "recovery" label would be new kernel ABI work.

## Triage 2026-11-11 (lane ne12, fresh seed 46fe8f6b6def)

**Verdict: LIVE — kept OPEN.** The title debt is unchanged; two of the four
unblock conditions are now met.

Re-checked against the tree at `origin/release/1.0.0` tip (this lane's branch):

1. `src/os/kernel/ipc/ipc_wire.spl` still has **zero importers** under `src/`
   (`grep -rn "ipc_wire" src --include='*.spl'` returns only the codec itself).
   Unblock condition 3 (wire `ipc_wire_encode`/`ipc_user_range_check` into
   `syscall_ipc.spl` and the ring-3 client) is NOT met.
2. `_handle_ipc_recv_state` (syscall 21) still returns
   `_ipc_materialize_received(header, received.payload)` — a kernel virtual
   address of a materialized envelope, not a count of bytes written into a
   ring-3 dest buffer (`src/os/kernel/ipc/syscall_ipc.spl:246-268`). The
   canonical syscall-21 dest-buffer recv ABI still has not landed.
3. **Unblock condition 1 — now met.** `_copy_owned_payload` is defined at
   `src/os/kernel/ipc/ipc.spl:63` (called at :369 and :458);
   `OwnedIpcReceiveStatus` is an enum at `src/os/kernel/types/ipc_types.spl:34`;
   `OwnedIpcReceiveResult` is a struct at `src/os/kernel/types/ipc_types.spl:42`.
   `IpcManager.send_owned`/`recv_owned` can now execute end to end (was: every
   passing send died at the undefined call).
4. **Unblock condition 2 — symbol repaired.** `sosix_fs_kernel_uninstalled_positioned_state_v1`
   is now defined at `src/os/sosix/fs/kernel_positioned_dispatch_v1.spl:51`, so
   the positioned-shim import closure loads.

**Guard spec status regression (load-blocked, not codec-broken):** the pinned
guard `test/01_unit/os/kernel/ipc/ipc_wire_transfer_spec.spl` now ends
`outcome=ERROR declared>=16 executed=0` under the seed interpreter. The error is
`semantic: ambiguous type 'VirtMemManager'` (tri-def across
arch/x86_64/paging.spl, memory/vmm.spl, memory/vmm_core.spl) — one of the
repo's known-live routed defects, surfaced loud by owner decision 2026-11-09
(ambiguous co-compiled bare names are compile errors). The codec spec could not
be re-executed in this lane; re-run it after the VirtMemManager tri-def owner
resolves that row.

Not carried by seedfix A (fa6939eb4b9e is JIT tuple unbox; this row is
kernel ABI/design debt, not codegen).

## 2026-11-13 triage (P3 misc-a lane, work/p3-misc-a-20261113)

**LIVE (confirmed)** — ne12: codec still has zero importers; syscall 21 still returns a materialized kernel pointer. Unblock conditions 1-2 now met (symbols defined); guard spec load-blocked by the routed VirtMemManager tri-def — re-run after the OS owner resolves it.

## 2026-12-11 lane I (work/rel100-ss2-lane-i-20261211) — PARTIAL, stays OPEN

`ipc_wire.spl` is no longer zero-importer: `src/os/kernel/ipc/syscall_ipc.spl`
now imports `ipc_user_range_check` and applies it in the two caller-buffer
syscalls, 132 (send source range, before `user_copyin_bytes_validated`) and
133 (receive destination range, replacing the bare `arg1 == 0` test). The page
walk already refused kernel mappings on the target; the policy now also holds
when no vmspace is registered, which is what the hosted lane exercises.

Evidence (aarch64 Linux host, Rust seed interpreter `bin/local/simple test`,
the deployed `bin/simple` is the bootstrap CLI and has no `test` command):

- `test/01_unit/os/kernel/ipc/ipc_owned_syscall_v1_spec.spl`: 10/12 before,
  14/15 after. "returns EFAULT for an unreadable send buffer" was red with
  `runtime: rt_volatile_read_u64 requires a positive non-null host address`
  and is green. Three cases added: kernel-half/straddling/wrapping send
  buffers, kernel-half and low-page receive buffers (message not consumed),
  and `ipc_owned_v1_encode` byte-identical to `ipc_wire_encode`.
  The one remaining red case (`SyscallId.X as u64` reads 0) is the enum-cast
  defect described above, unchanged.
- `ipc_wire_transfer_spec.spl` 16/16 (the guard loads again; the
  VirtMemManager load block noted on 2026-11-11 is gone).

Not done, deliberately:

- Syscall 21 still returns a materialized kernel address. No dest-buffer form
  was added; the comments in `syscall_shim_ipc.spl` and the handler docstrings
  now state the implemented ABI instead of the never-landed one, and point at
  133 for the caller-buffer form.
- `ipc_owned_v1_encode` was NOT replaced by `ipc_wire_encode`. They are
  byte-identical for every delivered message (`send_owned`/`recv_owned`
  enforce `payload_len == len`, `cap_count == 0`, payload <= 4096) and the new
  spec case pins that, but `ipc_wire_encode` has never been compiled into a
  kernel image and the encoder is on the WM receive path; swapping it needs a
  boot transcript this host cannot produce.
- Syscall 20's copied-service path still reads `arg2` through
  `rt_copy_user_byte` with no range validation (that primitive's contract is
  "callers validate first"). The policy was not applied there: the aarch64
  Limine kernel links at `0xffffffff80100000`, so a kernel-resident sender
  passing a kernel buffer would be refused, and that cannot be ruled out
  without a boot. This is a live unvalidated kernel read and needs an owner.
- The ring-3 C client is untouched.

Missing evidence: any QEMU/board boot of a kernel built from this tree.
