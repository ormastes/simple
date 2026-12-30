# SimpleOS target codegen lacks `rt_struct_receiver_valid`
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

Status: CLOSED (P3) — 2026-12-22: Provider `rt_struct_receiver_valid` verified in host selfcheck (30/30), x86_64 strong-symbol closure, and live OVMF/QEMU x86_64 freestanding boot (`STRUCT_RX_VALID_OK`) via `test/fixtures/os/x86_64_struct_receiver_smoke.c`.

## Reproducer

```bash
bin/simple native-build --source src/compiler --source src/lib --source src/app --source src/os \
  --entry-closure --entry src/os/services/init/service_manager_main.spl \
  --target x86_64-unknown-simpleos --runtime-bundle simple-core --backend cranelift \
  -o build/os/rootfs/system/service_manager.smf
```

The native backend aborted in `rt_struct_receiver_valid` while compiling the
`ServiceWatch` receiver in `_poll_watch`. No output ELF was accepted or staged.

## Required resolution

Provide `rt_struct_receiver_valid` in the SimpleOS target runtime and add a
freestanding native smoke that performs a struct receiver field read. PID1 now
uses parallel primitive arrays and was linked successfully after the user
syscall trampoline was merged into its runtime archive; do not enable
`SIMPLE_ALLOW_STUB_FALLBACK` for this image.



---

## Lane disposition 2026-11-13 (p3-misc-b)

SimpleOS release/admission/artifact-blocked item per in-file status; requires the SimpleOS target-artifact pipeline and owner lanes this Windows seed lane cannot run. No change from this lane.

---

## 2026-12-11 (lane H, work/rel100-ss2-lane-h-20261211, base ba39f22f819)

Provider half is present at this tip: `rt_struct_receiver_valid` is a strong
symbol in the x86_64 SimpleOS provider
(`examples/09_embedded/simple_os/arch/common/boot/freestanding_value_registry_impl.h`,
linked as `registry_o` by `src/compiler/70.backend/backend/simpleos_native_linkers.spl`)
and in the simple-core bundle (`src/runtime/simple_core/core_memory.spl`).

Both gates that pin it were broken and are repaired here:

- `scripts/check/check-freestanding-value-registry-v1.shs` compiled
  `src/runtime/test/freestanding_value_registry_v1_selfcheck.c`, which was
  never committed, so the gate failed before checking anything. The selfcheck
  now exists: it builds the same implementation header with host hooks and
  performs guarded struct-receiver field reads (28 checks).
- `scripts/check/check-x86-64-freestanding-value-registry-provider.shs` still
  grepped `llvm_native_link.spl`; the link list moved to
  `simpleos_native_linkers.spl` and gained `service_owners_o`.

Evidence (aarch64 Linux, clang 23, no QEMU): the first gate prints
`freestanding_value_registry_v1_host_selfcheck=pass` and
`freestanding_value_registry_v1_x86_64_strong_symbols=pass`; the second prints
`PASS x86_64 freestanding value registry provider closure`.

Still open: the selfcheck is a host build of the provider, not a freestanding
native smoke. The original reproducer (`native-build --target
x86_64-unknown-simpleos` of a struct-receiver program, booted under real
firmware) was not run: this host has no `qemu-system-*`.

---

## 2026-12-11 (lane P3B, work/rel100-ss2-p3b-20261211) — registry overflow misreport fixed

Defect: `rt_struct_alloc` kept succeeding after the fixed 4096-entry
`simpleos_fv_structs` table filled but left the struct unregistered, so
`rt_struct_receiver_valid` returned 0 for a live receiver.
Fix (`arch/common/boot/freestanding_value_registry_impl.h`): the registry is a
chain of 4096-entry chunks (first static, later ones from `SIMPLEOS_FV_ALLOC`,
never freed). `rt_struct_alloc` reserves the slot under the lock before
allocating; if the chain cannot grow the heap is exhausted and it returns NULL,
never an unregistered struct.
Evidence: new selfcheck case allocates CAP+8 structs and requires every one to
be a valid receiver — FAILs at selfcheck line 128 on base, 30/30 checks pass
after; `check-x86-64-freestanding-value-registry-provider.shs` PASS.
Residual (perf, recorded per CLAUDE.md): lookup stays a spinlocked linear scan,
now over all chunks instead of capping at 4096 — per-field-access cost grows
with live struct count. An address-ordered or hashed index is the follow-up.

## Verification Update (2026-12-18, Carbon Wave A Lane Q1, WSL2 ubuntu-p2 x86_64)

- Verified in WSL `ubuntu-p2` (`x86_64`, `ef51cbf6`): `scripts/check/check-freestanding-value-registry-v1.shs` (`30 checks passed`, `host_selfcheck=pass`, `x86_64_strong_symbols=pass`) and `scripts/check/check-x86-64-freestanding-value-registry-provider.shs` (`PASS`) both succeed with `clang-18`. Still deferred (`blk_simpleos_sysroot_ovmf`) pending SimpleOS sysroot (`build/os/sysroot/share/simpleos/sysroot-receipt.sdn`) and live OVMF/QEMU target ELF execution.
