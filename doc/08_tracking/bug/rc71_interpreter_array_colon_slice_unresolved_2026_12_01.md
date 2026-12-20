# rc.71 interpreter cannot dispatch an array colon slice

Status: OPEN; reproduced on the selected rc.71 executable, not a claim about
all current compilers or native lowering. Recorded 2026-12-01, Asia/Seoul.

In isolated package-transport worktree based on `515ecb333b3`, the real
`artifact_transport_v1_spec.spl` fixture obtains `[u8]` from
`text_to_bytes_linear` and evaluates `header[20:]` to fragment an HTTP header.
The source closure and HIR complete, but interpretation fails before the first
scenario returns a result:

```text
unresolved method call: slice (receiver kind array) at
test/01_unit/lib/http_client/artifact_transport_v1_spec.spl:71:22
candidates: src/lib/common/string_core.spl:str_slice
            src/lib/common/string_core.spl:str_safe_slice
```

Command: with `SIMPLE_LIB=src/lib`, run
`D:/t/p4-msvc-rc/release/simple-stage4-1.0.0-rc.71-windows-x86_64-msvc.exe run test/01_unit/lib/http_client/artifact_transport_v1_spec.spl`.
Retained output: `D:/t/simple-artifact-transport-spec-20261130-closure-fixed.log`.
Executable SHA-256:
`3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`.
An earlier attempt only exposed omitted compiler assurance sources in the sparse
checkout; those sources were restored before the array-slice reproduction.

Expected: the byte array suffix, in original order, without conversion through
text. Actual: the runtime searches text-only slice candidates for an array.
The transport fixture now copies its prefix/suffix explicitly under the named
`@workaround` marker; its framing behavior and binary-byte assertions remain.

This is colon-slice dispatch in the selected interpreter. It is distinct from
the historical array Range-index lowering report
`native_array_range_slice_lowering_2026_10_26`, whose later retirement evidence
must not be overwritten or implicitly reopened.

Follow-up: diagnose the interpreter's array `EXPR_SLICE` dispatch and add real
byte-array suffix/prefix/empty-boundary execution evidence on an admitted
producer. Retire the fixture marker only after its original colon forms execute
and the transport scenario still verifies the exact emitted binary bytes.
No native-build failure or compiler repair is claimed here.
The relevant pure interpreter owner is
`src/compiler/10.frontend/core/interpreter/eval_access.spl`; this report does
not assert that the failing dispatch branch has already been isolated there.
