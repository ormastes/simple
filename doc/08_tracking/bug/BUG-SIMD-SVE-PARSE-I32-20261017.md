# BUG-SIMD-SVE-PARSE-I32-20261017

Date: 2026-10-17.
Status: CLOSED (2026-12-19) — verified on real `linux-aarch64` SVE2 silicon (`thor`: `sve_rdvl_vector_length.c` `PASS: sve vl bytes=16`, `simd_capabilities_spec.spl` 12/12 PASS, `simd_capabilities_extern_backing_spec.spl` 6/6 PASS) and re-verified on `linux_x86_64` (12/12 + 6/6 PASS; `doc/08_tracking/evidence/audit_fixed_batch2_2026-12-19.md`).
Authoritative DB reconciliation pending; no qualified DB tool is available.

The SVE vector-length reader in
`src/compiler/30.types/simd_capabilities.spl:453` calls text.parse_i32(), which
has no method implementation or builtin lowering in immutable producer0015.
The real MIR rejects it; a const-zero unresolved-call warning is not success.
Focused cycle two fails that module before object emission.

Use the existing pure-Simple canonical
`std.common.convert.try_parse_i32(text) -> i64?`. It delegates to a checked
signed-i32 range parser. Trim input as before, map invalid/out-of-range results
to zero, and narrow only an already range-checked i64 to i32. The existing
positive-byte guard, multiplication by eight and default zero SVL remain.
Negative, zero, invalid and out-of-range input cannot update the reported SVL.
No unchecked integer parser, custom parser or fabricated ABI is introduced.

The converter is a real additional source dependency, copied unchanged from
the same frozen15f7 source. It declares no further module imports. Final probe
exercises actual converter boundaries and invalid input and validates the
EVEX register arrays as well as the original x86 immediate cases.

Evidence: co-located-cycle2/compile.log; actual fatal source line is retained
inside the admitted source snapshot. Focused cycle three subsequently passed
MIR65/65 and emitted54 new AMD64 COFF objects after the fix. Runtime discovery
then failed because the tiny project has no src/runtime. Strict manual
completion reused those54 new objects, the canonical entry and38 verified C1
runtime objects. The sole execution exited0 with exact80-byte PASS stdout and
empty stderr, including fourteen checked signed-i32 parser cases. Executable
pre/post SHA256: 724f23e723bbc4ab8f9f77d57284f6d10f156c225f120d14a95ea884a81024bf.
The AArch64 OS-file-reading path itself, broad compiler/lib/MCP qualification
and dedicated BDD execution remain unrun.
