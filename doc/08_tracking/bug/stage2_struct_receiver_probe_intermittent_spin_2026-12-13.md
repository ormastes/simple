# Stage 2 intermittently spins in the struct-receiver admission probe (MIR lowering)

- **Severity:** P1 (blocks every Stage 2 build when it hits)
- **Found:** 2026-12-13, lanes sub4 push / seedab / me-topup
- **Component:** Stage 2 compiler (compiled-in MIR lowering), bootstrap gate
  `scripts/check/check-bootstrap-stage2-struct-receiver.shs`
- **Status:** open (cause not isolated; gate now bounded)

## Symptom

The first `native-build` in the gate compiles
`src/compiler/bootstrap_admission/bootstrap_struct_receiver_guard.spl` with
`SIMPLE_BOOTSTRAP=1 SIMPLE_NO_STUB_FALLBACK=1`. It sat at 99.9% CPU, one thread,
flat RSS (22 MB or ~426 MB), for more than 2 h. The progress log stopped at
`current=mir_setup:struct_prescan`. Stage 2 binaries built from release
`2f2aeb4b1b9` (seedab lane, deployed seed), `9799e11c7ba6` (push lane) and
`3a326b0e74f` (me-topup, binary saved as
`~/.claude/handover/sub4-20261213/stage2_3a326b0_probehang`) all hit it.

## Reproduction (intermittent)

```sh
cd <release checkout>
SIMPLE_BOOTSTRAP=1 SIMPLE_NO_DEPRECATED_WARNINGS=1 SIMPLE_NO_STUB_FALLBACK=1 \
  timeout 90 <stage2> native-build --target aarch64-unknown-linux-gnu --backend llvm \
  --runtime-bundle core-c-bootstrap --source src/compiler --source src/app --source src/lib \
  --entry-closure --threads 1 --cache-dir <fresh> \
  --entry src/compiler/bootstrap_admission/bootstrap_struct_receiver_guard.spl \
  --runtime-path <stage2-runtime-authority> -o <out>
```

Harness: `~/.claude/handover/sub4-20261213/hang/probe.sh`; logs `hang/*.log`.

| Run (stage2_3a326b0_probehang) | Result |
|---|---|
| 23:09–23:20: 5 runs | 3 timed out (60–240 s); with `SIMPLE_COMPILER_PHASE_PROFILE=1`, `mir_setup:struct_prescan` took 22.7 s (one-module closure), then it spun in `lower_to_mir` of the guard module |
| 23:21 onward: 7 runs, including cold `build/scv`, `setarch -R`, and under gdb | all passed in 5–30 s |
| old `stage2_5fc6704` (base `9ea36e1a072`), same source, same env | passed (5 s) |

So the trigger is compiler-side (the old binary passes on the same source). It is
nondeterministic, and it is not explained by ASLR or by the cold scv cache. Under gdb
the run completed, so no backtrace was captured (`ptrace_scope=1` blocks attaching).
Candidate compiler range: `9ea36e1a072..2f2aeb4b1b9`. That covers MIR commits
65b03174aa0, 9857250a0b2, 6620ad6d2d4, 2f36688b423 (prescan now calls
`function_signature_ownership_proof(..., true)`), d54560a6e15, e8dd0e075ea and 707f93e4a02.

## Mitigation

The gate's first `native-build` is now bounded by
`STAGE2_RECEIVER_PROBE_TIMEOUT_SECONDS` (default 600), so a spin fails the gate
instead of holding the build for hours.

## Closing gate

The cause is identified with a backtrace or a deterministic reproducer, fixed, and the
probe passes 10/10 on a Stage 2 built from the fix.

## Concurrency experiment (2026-12-14)

The same harness was run 4 copies at a time from one source tree, `SIMPLE_BOOTSTRAP=1`,
each copy with its own `--cache-dir`. The normal run is 5–7 s.

| Round | Cache scope | Results |
|---|---|---|
| a (3 copies) | shared `default` | 7.5 s, 7.3 s, **120 s** |
| b | shared | 5.4 s, **SIGSEGV (rc 139) at `mir_setup:struct_prescan`**, 5.3 s, 5.2 s |
| shA, shB (warm) | shared | 8 of 8 ok in about 5 s |
| scB | distinct `SIMPLE_CACHE_SCOPE` per copy | **spin killed at 263 s**, 5.3 s, 5.3 s, **136 s** |

Inspected live, the spinning copy (scB1) showed:
- `wchan` 0, one thread, 105 non-voluntary context switches.
- No change in `rchar`/`wchar` over 5 s.
- No lock, cache or temp files open; only its stdout log.

It is a pure single-thread compute loop, not a lock, CAS or I/O wait. A per-copy cache
scope does not prevent it. A scv snapshot store populated by the old binary does not
trigger it (2 of 2 ok), and ASLR off does not prevent it.

A SIGSEGV in the same phase points to memory unsafety in the compiled Stage 2 MIR setup
or lowering. Garbage or cyclic data would explain both outcomes: a crash, or a walk that
never ends. Concurrency only raises the hit rate, through memory pressure or
page-content variance.

Next step: catch a spinning copy as a gdb child while 3 peers run, and sample `bt`.
