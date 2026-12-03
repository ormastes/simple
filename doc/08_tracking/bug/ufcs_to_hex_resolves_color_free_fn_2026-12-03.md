# `n.to_hex()` on an i64 resolves to the free `to_hex(color: Color)`

Status: open (seed interpreter method resolution). Worked around in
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
