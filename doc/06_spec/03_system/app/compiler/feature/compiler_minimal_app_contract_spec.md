# Minimal application fixture acceptance (M00–M30)

Source: `test/03_system/app/compiler/feature/compiler_minimal_app_contract_spec.spl`.

Manual mirror status: **source-mirrored, executable regeneration pending**. Native build and SSpec execution depend on a separately admitted compiler and retained artifacts. This document does not claim a runtime PASS.

## Contract

The four required programs are independently compiled from
`test/03_system/app/compiler/feature/fixtures/`.

| Fixture | Source | Primary invocation | stdout | stderr | Exit |
| --- | --- | --- | --- | --- | ---: |
| M00 | minimal_app_m00.spl | no application args | empty | empty | 0 |
| M10 | minimal_app_m10.spl | no application args | Hello World + LF (12 bytes) | empty | 0 |
| M20 | minimal_app_m20.spl | World | empty | empty | 0 |
| M30 | minimal_app_m30.spl | World | Hello World + LF (12 bytes) | empty | 0 |

The fixture manifest `minimal_app_fixture_contract.sdn` specifies every
ordinary input and expected byte sequence. A zero-length hex string specifies
zero bytes. A missing argument slot is also empty, with the application argument
count distinguishing absence from an explicitly empty argument.

M10 and M30 use the existing checked byte IO facade on the inherited stdout
descriptor. They return status 1 if output fails. The argument cases use the
existing owning argv API and treat element 0 as the executable name. They report
usage on inherited stderr for zero or more than one application argument and
report the M20 mismatch separately. Diagnostic output write failure returns 1.

The ordinary implicit-print diagnostic companion
`minimal_app_m10_default_text.spl` is built separately. Its output semantics and
write-error handling are those of the default text API, so it is not substituted
for the portable checked M10 row.

## Execution

Each native application artifact must be provided under the directory identified
by `SIMPLE_MINIMAL_APP_BIN_DIR`, using the source basename without its .spl
extension, optionally with .exe. The runner fails closed if an artifact is
missing or both forms exist. Each process is run directly through bounded
byte capture, with distinct stdout and stderr checked against expected UTF-8 bytes without decoding or trimming. Compiler
identity and artifact admission are measured by the existing performance
campaign; this spec checks application observations only.

The seven SSpec scenarios check M00's no-output exit, M10's exact 12-byte output,
M20 valid/mismatch/count cases, and M30 varied ASCII/UTF-8, empty, quoted,
whitespace and leading-hyphen/count cases. The expected Unicode input includes a
supplementary scalar and a combining sequence. Unmodified M00 has no output event.

This is executable semantic acceptance for the plan's section 3. It does not
claim timing, peak memory, native-code provenance, or unavailable-platform
success. Actual target-specific failing-output redirection, maximum argument
lengths, lifecycle measurements and cross-target qualification remain deferred.

## Named lifecycle measurement

Use the shared direct-launch controller for each independently built native
artifact, after verifying the fixture contract:

```sh
python3 scripts/check/lib/startup_process_measure.py --runs 30 --timeout 10 --format lifecycle-samples --stdout-hex 48656c6c6f20576f726c640a --stderr-hex "" -- /absolute/path/minimal_app_m10
```

Each elapsed sample validates exact stdout, stderr and exit status. Memory
is collected in a separate run with the same contract. Windows reports
`peak_working_set_bytes` and `peak_pagefile_usage_bytes` from the retained
child handle; these are distinct counters, not both resident RAM. Linux
reports `peak_lifecycle_rss_kib` from GNU time, which can include an
inherited accounting floor and must not be presented as an exact small
image resident peak. A failed, zero or unavailable counter is explicitly
unavailable; partial Windows observations preserve the available counter
without claiming a complete measurement. Legacy `samples` output is
unchanged. Keep artifact identity, producer, sample count, OS and cold/warm
state with the measured receipt.
