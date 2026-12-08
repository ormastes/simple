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
