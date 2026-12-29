# Native build: `text * int` gives wrong bytes or crashes

- **Status:** open
- **Severity:** P1, silent wrong data
- **Found:** 2026-12-29, rc-1.0.0-rc.87 linux-x86_64 `native-build --release`

`"30" * 4` in a program of three prints ends with SIGSEGV. Inside a longer concatenation it does not
crash: each `"30" * 64` in `test/01_unit/lib/common/crypto/ed25519_operation_message_regression_spec.spl`
adds 8 bytes to the decoded message instead of 64, and the content differs between builds. That spec
fails 2 of 3 examples natively for this reason. With the six repeats written out as literals it passes 3 of 3.

The result looks like integer multiplication of the text's address; the generated code was not inspected.
`text.repeat(n)` and the interpreter were not tested.

Reproducer:

    fn main() -> i64:
        val a = "30" * 4
        print "literal len={a.len()} {a}"
        0

## Also seen: `use std.spec.{describe, it, expect}` does not build natively

Specs that name the imports in braces stop with `unresolved method call: to_equal`; the same file with
`use std.spec.*` builds and passes. Four Ed25519 specs needed that change in a temporary copy to run.
