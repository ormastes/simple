# Native structural session equality compares an opaque DeviceId by word

At source `35d11ac93f440ac2c3bd9787c374b5a1439c82b8` the private Linux
`test/fixtures/devhub/project_permit_issuer/main.spl` built with the admitted
Stage 2 binary at SHA-256
`11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`.
The resulting executable SHA-256 was
`3bc38097e54e0d7dd8860f1f7badacc5af29cd9d54d569249199a7a896fe3775`.
A direct current-session check succeeded, then issuance using the same
caller, store, operation, scope and clock returned `CALLER_SESSION_MISMATCH`.
The fixture exited 46. A prior production shape at `a0ac48b20a3a`
returned the same denial and exit.

Static inspection of the exact link inputs located one defining object
for `devhub_project_current_session_v1`. Its SHA-256 was
`f929051a53d19fe735071f627ecda0c9f104ae401732caa7d6b4ababc7124c97`.
The session's first three identifier wrappers were compared through their
text values. At offsets `0xbe6` and `0xc05`, the generated code loaded both
fourth fields directly from record offset `0x18`. The relocation at offset
`0xc0a` called `rt_native_eq`. This field is `DeviceId`, whose sole semantic
field is text. The module imported the other three identifier types
explicitly. The generic native equality owner supports word identity and
structural string, numeric, array and enum cases. It cannot establish the
equality of two separately allocated ordinary DeviceId records by their
inner text. The issuer method's generated argument preparation also
contains record-copy allocations. The recorded run did not trace the
address values or select between the two source locations sharing that
denial code.

The production authority boundary now compares every session field by
its declared value. The scoped fixture constructs a fresh DeviceId with
separately produced equal text, admits that session, and refuses a genuinely
different device. A compiler regression should require value equality for
nested records reached through the containing type's import, including a
comparison across a method argument copy. The issue remains open in the
compiler.
