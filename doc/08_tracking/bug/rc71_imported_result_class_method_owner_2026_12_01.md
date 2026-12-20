# RC71 inferred imported Result class loses method owner

Status: observed in the RC71 Windows P4 candidate interpreter; current-source
native behavior is not qualified by this report. Date: 2026-12-01.

While checking the new pure stored-gzip encoder from source base `0cb42b7d70e`,
`D:/t/p4-msvc-rc/release/simple-stage4-1.0.0-rc.71-windows-x86_64-msvc.exe run`
accepted an imported class's Result-producing constructor, but an inferred local
binding could not dispatch `start()`:

```simple
var encoder = match GzipStoredEncoderV1.create(limits):
    case Ok(value): value
    case Err(_): panic("constructor refused")
val output = encoder.start()
```

The actual diagnostic reported `unresolved method call: start (receiver kind
object)` and offered unrelated `external_payload_start` candidates. The captured
log is `build/test-artifacts/gzip-stored-encoder/probe-assert.log` in the isolated
encoder worktree. No successful gzip output was inferred from that run.

A smaller diagnostic with `var encoder: GzipStoredEncoderV1 = match ...` and no
filesystem-provider imports emitted correct independently decoded gzip bytes.
Both explicit typing and the IO import closure changed together; this does not
isolate inference from a possible module-owner/dispatch collision. This is an
older-producer diagnostic observation, not a required language restriction or
proof that the current compiler has the same defect. The library
API remains typed and returns `Result<GzipStoredEncoderV1, GzipStoredEncodeErrorV1>`.

A regression should check both inferred and explicit imported Result bindings
against the same real class methods under the current admitted interpreter and
native backends. Do not replace that check with source-string presence assertions.
