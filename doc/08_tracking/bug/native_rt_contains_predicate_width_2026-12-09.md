# Native contains predicate reads stale upper return bits

Status: reproduced; compiler repair and qualification outstanding.

Producer: Stage 2 admitted compiler SHA256
`11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`.
Source: `50847938de463f10090d05993b4a1d6a19b5a311`;
fixture: `test/fixtures/llm_caret/a2ui_trace_evidence/main.spl`.

Native build succeeded; run exited 26. At the 257th distinct matrix row,
the projection rejected a unique key. GDB observed the runtime call with
256 existing entries and key
`6:simple5:rev:14:g-208:scenario8:page-2565:rev:1`: RAX returned 256.
The low byte was zero, but the caller compared the full register to zero.
The runtime definition in `src/runtime/runtime_native.c` returns
`int8_t`; the polymorphic contains branch in
`src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`
declares and reads an i64 return. This mismatch is consistent with
the observed false-positive predicate.

Expected: a missing element returns false regardless of existing array
length; present elements return true. Repair the foreign return ABI and
normalize the actual narrow result. Qualify both outcomes at 255, 256,
257 and larger lengths in native code, including polymorphic receivers.
The full bootstrap repair-cycle budget is exhausted; no compiler fix or
new bootstrap qualification is claimed here.

The A2UI row validator adopts the keyed dictionary approach already
used by `screen_table.spl`, avoiding a quadratic ordered-list scan while
preserving order separately. This does not resolve the compiler defect.
