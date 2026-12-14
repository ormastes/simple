# TODO 1448 — Lean enum signature verification

Source `12491dde36b71573dd536ef12fa226a8a7d47b24`. The compiler-library interpreter on Linux x86-64 ran
selected cases from the two specs below. Receipt digests identify the
complete spec files. The selected cases ran in separate processes.

- `test/01_unit/compiler/verify/source_model_v1_spec.spl` passed the actual enum match, directory-qualified source path
  and regular-file worker cases. The first case checks both constructors,
  32-bit results 11 and 22 and the unchecked formal status.
- `test/01_unit/compiler/verify/lean_enum_segment_type_spec.spl` passed both examples. The emitter rejected a signature with
  unknown parameter arity, an opaque argument and a retained opaque drop.
  The ordinary nominal path also rejected a native-only opaque temporary.

The physical trap block still owns the invalid-tag message. Its temporaries
are outside the validated enum segments. The deployed CLI is tracked by
TODO 1279 and was not exercised.
