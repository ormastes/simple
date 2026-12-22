# rc.71 native-build with low-memory and two threads panics during HIR

- Status: open
- Severity: P2
- Observed: 2026-12-22 on rc.71 `simple.exe native-build` (llvm, x86_64-pc-windows-gnu, entry closure), sha256 3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f, tag commit 8d226d6a95bd; the binary itself looks older, see option_narrow_trait_field_assign_empty_owner_2026-11-29

## Symptom

```
native-build --source src/lib --entry src/lib/zz_vkeq_probe.spl --entry-closure --strip --backend llvm --target x86_64-pc-windows-gnu --low-memory --threads 2 --cache-dir build/ncache --mode one-binary --output build/vkeq/probe_jobs.exe
```

ends with `PANIC: bounds_check intrinsic index=0 len=0`. Two runs, the same line of
the error log (1159) both times. The last progress line before it is the release of
`windows_memory_headroom_v1.spl`, file 92 of 92 in the surface phase. The lane that
ran it saw the HIR progress stop after 30 of 92 modules, at `lib.common.types`.

The same entry with `--threads 4` and without `--low-memory` passed HIR and MIR.

## Not known

- Which of the two flags matters. The shared theme README (17:33) reports a third
  panic at `lib.common.types`, in 3 of 3 low-memory builds that got that far, and about
  twenty builds without the flag that passed HIR. `--threads 2` alone was not tried.
- The cause and the failing array.
- Whether current source does the same.

The tree carried a local, uncommitted change to `simd_span_routes.spl`.

## Workaround

Do not pass `--low-memory`; use `--threads 4`.
