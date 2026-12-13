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
