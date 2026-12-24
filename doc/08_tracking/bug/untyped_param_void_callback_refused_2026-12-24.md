# A callback without a result is refused for an untyped parameter

- Status: CLOSED (fixed) 2026-12-24
- Severity: P2 (a valid program does not build; the message is clear)
- Found: 2026-12-24, macOS arm64, LLVM, admitted Stage 2 `26ae7c85553b` (source `afe3fab680b`). Not platform specific.

## Symptom

```
fn apply0(callback):
    callback()
fn hello(): print "hello"
fn main(): apply0(hello)
```

```
MIR lowering error: dynamic callback result type has no admitted tagged scalar adapter
```

`apply0(\: hello())` gives `dynamic callback lambda body has no admitted scalar effect adapter`.
The interpreter runs both.

## Range

- All in one file: refused by this compiler and by one built on 2026-12-23 from #20345's branch.
- `apply0` imported: the 2026-12-23 compiler built it and it printed `hello`. This one refuses it.
  #20345's own code is in both compilers, so a later release change passes the callee's
  function type to importers. The commit was not searched for.

## Where

`lower_any_callable_argument` accepts only scalar results (`any_callable_scalar_type_supported`)
and a short list of lambda bodies. A callback without a result has no adapter.

## Related

`test/01_unit/compiler/mir/inferred_callback_word_abi_spec.spl` passes 11 of 18 on the seed, before
#20345 as well as at `5bc8803d404`.

## Fix (2026-12-24)

The adapter for a callback whose result is unit now makes the call and yields `nil`, as the
interpreter does. This covers a named function, with or without arguments, and a lambda
whose body is a call to one. Such a call stays refused as an operand inside a lambda body.

Checked on macOS arm64, LLVM, with a compiler (`6fd692ccecb7`) built by the seed from the
fixed source, with the callee imported and in the same file. In the prevention spec the 3
failing cases are not from this change: two write `Any`, which the frontend now refuses in
safe code, and one expects an explicit unit return to leave the body without a value.

Not covered: a callee that calls its parameter in a body of more than one statement, see
`untyped_param_callback_needs_single_statement_body_2026-12-24`.
