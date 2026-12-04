# `n.to_hex()` on an i64 resolves to the free `to_hex(color: Color)`

Status: FIXED in seed `bec67a7cec4` (seed interpreter method resolution). Worked around in
`test/01_unit/lib/common/web/browser_session_spec.spl` (`_browser_image_hex`
formats hex digits by hand).

## Observed

Seed `/home/yoon/.cache/simple-interim-seed/f43f68c218e/simple`, release/1.0.0
at `5f2c3575639`. `browser_session_spec.spl` restored its PNG fixture helper:

```simple
fn _browser_image_hex(bytes: [u8]) -> text:
    var out = ""
    for byte in bytes:
        val piece = byte.to_i64().to_hex()
        out = out + if piece.len() == 1: "0{piece}" else: piece
    out
```

Every scenario calling it failed with:

```text
semantic: undefined field 'r': cannot access field on value of type 'i64'
```

The spec imports, through `std.gc_async_mut.web.browser_session_runtime.*`,
a module graph that reaches `src/lib/common/color/convert.spl:194`
`pub fn to_hex(color: Color) -> text`. The UFCS lookup for `i64.to_hex()` binds
that free function even though its parameter is `Color`, then reads `color.r`
from the integer.

## Expected

A receiver whose type does not match the free function's first parameter
must not bind to it. The built-in integer `to_hex` should win, or the call
should fail to resolve at compile time. Reading a field off the wrong type at
runtime is the worst outcome.

## Repro (shape)

```simple
use std.common.color.convert.{to_hex}
fn main():
    val n: i64 = 255
    print(n.to_hex())   # expected "ff"; observed field-access error on 'r'
```

Same class as `native_primitive_to_i64_ufcs_collision_2026-07-24.md`
(leaf-name method resolution binding an unrelated imported function).

Test-side workarounds (hex digits by hand) are in `browser_session_spec.spl`
(`_browser_image_hex`, #13955) and
`simple_web_browser_engine_security_spec.spl` (`_csp_alias_png_hex`,
lane work/browser-inline-bg-error-csp-20261203). The compiler bug stays open.

## Investigation 2026-12-04 (record only; fix is in the Rust seed)

Root cause: `src/compiler_rust/compiler/src/interpreter_method/mod.rs:501`
`try_exec_ufcs_method` looks up the free fn by method name only
(`caller_bound_function(method, functions)`) and binds the receiver as arg 0
without checking it against `func.params[0]`'s type. It is called from the
method-dispatch fallback at `:1982` and `:2305`, and runs for an `i64` receiver
whenever the builtin int methods did not claim the call first.
`to_hex` is a builtin on int/uint (`interpreter_method/primitives.rs:96`,
`interpreter_method/mod.rs:1096`), but in the nested-call path
`x.f().to_hex()` it is not reached (see below), so the `Color` free fn wins.

Repro (seed f43f68c218e):
- `run` of a file with `val x: i64 = 255; print x.to_hex()`, with or without
  `use std.common.color.convert.*`: prints `ff` (does NOT reproduce).
- Same call inside a helper `fn hx(bytes: [u8])` doing
  `byte.to_i64().to_hex()`, run via `simple test` with the browser_session_runtime
  import: `semantic: undefined field 'r': cannot access field on value of type 'i64'`.
  Without any import: `method 'to_hex' not found on value of type i64 in nested
  call context` (`interpreter_helpers/method_dispatch.rs`), so the builtin is
  missing on the chained-receiver path and UFCS fills the gap when a free
  `to_hex` is visible.
- Free `to_hex(` in `src/lib`: `common/color/convert.spl:194` (Color); the
  other three are `static fn` members (trace32 x2, lldb_dap).

Fix (seed, needs redeploy, owner decision): in `try_exec_ufcs_method`, reject
the candidate when `func.params[0]` has a declared type that does not accept
`recv_val`; and route int `to_hex/to_bin/to_oct` on the chained-receiver path
to the builtin. Not fixed here: Rust seed change.

## Resolution 2026-12-04 (commit `bec67a7cec4`, seed redeploy)

- `ufcs_receiver_accepted` (`interpreter_call/mod.rs`) is applied at all three UFCS
  fallbacks (`interpreter_method/mod.rs` x2 via `try_exec_ufcs_method`, and
  `interpreter_helpers/method_dispatch.rs`). A primitive receiver (int, float, bool,
  text) is rejected when `params[0]` is declared as a known class or enum that it is
  not. The gate does not check untyped, generic, trait or alias `params[0]`, or an
  aggregate receiver; that narrower scope is deliberate.
- In the nested-call dispatcher, Int/UInt `to_hex`/`to_bin`/`to_oct` now reach the
  builtin.
- Red to green:
  - `test/01_unit/lib/int_to_hex_ufcs_spec.spl` passes 2 of 3 on f43f68c218e and on
    the pre-fix release build, with the chained case failing on `undefined field 'r'`.
    It passes 3 of 3 on the new seed.
  - The Rust tests `ufcs_receiver_type_gate_tests` fail 3 of 4 with the gate disabled
    (same message) and pass 4 of 4 with the gate on.
  - The original shape (`_browser_image_hex`, importing only
    `browser_session_runtime.*`) fails on f43f68c218e and passes on the new seed.
- The test-side workarounds in `browser_session_spec.spl` and
  `simple_web_browser_engine_security_spec.spl` can now be removed. They are left as
  is in this change.
