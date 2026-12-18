# SOSIX executable gates blocked by incomplete runtime wide-integer merge
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Date:** 2026-08-11  
**Status:** verification_pending (was open, concurrent-owner integration required)

## Impact

The SOSIX FS v1 executable specifications and release-lineage QEMU reruns need
a deployed pure-Simple compiler. The single cache-preserving bootstrap attempt
failed at Stage 2 and correctly refused Rust-seed fallback.

## Retained evidence

Log:
`build/bootstrap/logs/x86_64-unknown-linux-gnu/stage2-native-build.log`

Initial failures were:

- conflicting `rt_dir_create` declarations;
- missing `runtime_terminal_signal_scope_impl.h`.

Another active runtime lane changed `runtime_native.c` while this failure was
being diagnosed: it split terminal ownership into `runtime_terminal.c`, removed
the missing include, and separated the C-path directory helper. One allowed C
syntax probe then passed both initial sites and reached a later incomplete
wide-integer merge.

The first remaining hard failure is at `runtime_native.c:3202`:

```text
unknown type name 'RtCoreUInt'
implicit declaration of function 'rt_core_as_heap_uint'
```

The file's current owner defines `RtCoreWideInt` and
`rt_core_as_heap_int`, while equality, dictionary-key, and typed-word helpers
still reference the former unsigned representation. There is also an earlier
implicit `rt_value_u64` warning. This is semantic integration work, not a safe
mechanical rename: signed wide integers and full-range `u64` values have
different comparison and hashing requirements.

## Resume gate

The runtime owner must finish and test one coherent representation across:

- boxing/unboxing;
- generic equality;
- array equality with packed `u64` elements;
- dictionary canonicalization, hashing, and equality;
- full-range `u64` typed-word conversion.

Then run one focused C runtime check. Only after it passes, resume the existing
bootstrap cache with:

```sh
env SIMPLE_NO_STUB_FALLBACK=1 scripts/bootstrap/bootstrap-from-scratch.sh --deploy
```

Do not delete `build/bootstrap/native_cache`, and do not accept a Rust-seed
result as SOSIX or QEMU release evidence.
## Follow-up convergence probe

A later, single C syntax probe retained under
`build/native_probe/runtime-bootstrap-convergence/` confirms the concurrent
runtime merge is still internally inconsistent. The first hard error is now
`runtime_native.c:2191`, where `rt_value_u64` is undeclared. Stale
`RtCoreUInt`/`rt_core_as_heap_uint` uses also remain at lines 3202, 3287, 3327,
and 7662 while only the replacement `RtCoreWideInt`/`rt_core_as_heap_int`
model is defined. No second bootstrap was attempted because the prerequisite C
syntax gate was red.


## Verification Update (2026-12-18, qsw-q2, wsl_ubuntu_p2_x86_64, CODE_SHA=c6bb3c78b09936b3e4fcf9caac8da43a3f7274e6)

- **Status:** `verification_pending` (held — runtime wide-int symbols compile with `clang`, but `check-simple-core-runtime-smoke.shs` failed on `archive_part_failed:core_any_ops`).
- **Live checks:**
  - `clang -fsyntax-only -Isrc/runtime -D_GNU_SOURCE src/runtime/runtime_native.c` -> `RC=0` (`RtCoreUInt`, `rt_core_as_heap_uint`, `RtCoreWideInt` defined).
  - `SIMPLE_BINARY=/dev/shm/q2bin/simple sh scripts/check/check-simple-core-runtime-smoke.shs` -> `archive_part_failed:core_any_ops` (`bootstrap native-build producer mismatch: SIMPLE_BINARY`).
- **Closure Gate:** Full SOSIX stage2 executable gate and `close_evidence` (`reproducer`/`prevention`) `_spec.spl` pair remain incomplete; kept `verification_pending`.
