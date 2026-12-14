# Stage 2 full CLI: unresolved compatibility SDN enum origin

- Frozen producer source: `5bfe9a5ccd9177aeb90909bd21943f1f7fd62141`.
- Admitted binary SHA-256: `5113610940bf2fc94e281a7a19d63059b4997d86a552476ca5795861e82d4e20`.
- Receipt: attempt 4 `stage2-compiler-tests/x86_64-unknown-linux-gnu/verification/logs/compiler_cli_build.log`, lines 10089–10090 and 10206.

The prior route and alias admission failures cleared; 7,378 logical rows
loaded and 64 HIR claims completed. The facade chase then reported
`facade=lib.sdn.__init__ item=SdnValue` and attributed `unresolved type:
SdnValue` to the importer `src/lib/io_runtime.spl`. No MIR claim was made.
Astra confirmed the canonical enum provider was present in the frozen source
selection and the facade had a bare export despite an explicit local import.

Candidate: retain the local import required by the facade bodies, but use an
explicit origin-bearing export for the enum. The test covers the actual
facade AST, an explicitly importing consumer and a callable-only consumer
with a competing same-named enum, checking canonical ownership of the
parameter and nested Result return. The full CLI build must pass the prior
failure point on a new frozen candidate. Until the test executes and the new
full CLI row succeeds, this is a source candidate, not a qualified repair.

### Reduced producer probe (non-reproducing)

The admitted attempt-4 compiler was run on two independent six-file Git
fixtures using the actual before/after facade and synthetic parser, enum,
I/O and consumer. Fixture commits: before `417cd289b96f7fa911124eed48968f35bfa8387d`,
after `689cf22ddbbf7b118178772a1a9ecb093b5449fb`. Both passed HIR and MIR
and reached native link, which failed because the deliberately small fixture
had no runtime source directory. This does not reproduce the full frozen
closure's failure or establish that the candidate fixes it. The full CLI row
remains the differential qualification gate.

## Terminal bounded attempt 6

Frozen source `d6e1edd777d2`; actual Stage 2 binary SHA-256
`11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`.
Native bootstrap compiled 1,748 modules with zero failures and passed
its compiler/runtime sanity. The subsequent verification matrix exited 1
and rejected Stage 2 for progression to Stage 3. The actual full CLI
reported the same unresolved `SdnValue` in `src/lib/io_runtime.spl`
despite the explicit enum-origin change (64 HIR claims, zero MIR
verdicts). The standalone test-runner build returned 0, but its native
sanity contract was recorded as UNQUALIFIED and the full CLI needed by
the repository test suites was not built; no suite execution is claimed.

Matrix summary SHA-256
`2dfb8181047459d2076de02ca2b580e6fa1cb01176dceb27144917625f05db1f`;
rejection SHA-256
`6f57ff722a76d7beb0d3513318f3a8b011115142c4f5b3f641752b69afd4e04c`;
outer log SHA-256
`53ef83e382374f9830726041c7fc8c543c043d806d4a85b33534d7b5be0f35cf`.
CLI build status 1 (963 s); runner build status 0 (1414 s), runner artifact
SHA-256 `185e9f2e2760d5f087a5ccc849fb31adfa9eab0f81bd7186115aba6e5ac15718`.
The module campaign was explicitly INCOMPLETE (17,509 inventory, seven
sealed compile results); its unexecuted-count field is not a qualification
denominator. The compiler bootstrap, interpreter and loader suites report
UNSUPPORTED/full-cli-artifact-not-built. Overall FAIL.

This ends the sixth and final bounded full bootstrap repair cycle.
Preserve the admitted Phase 2 diagnostic artifact and runtime capsule; do
not resume Stage 3 or report an installed SDK. The separate targeted
worker-sibling signature investigation is a source repair/diagnostic,
not a new full bootstrap. The prior decimal/parser source repair allowed
the seed-built Stage 2 compile to proceed but its own executable
conformance cases still need their dedicated verification.
