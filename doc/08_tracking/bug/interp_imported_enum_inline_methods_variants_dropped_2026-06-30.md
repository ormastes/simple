# Bug: `std.sdn.*` resolves to a STALE bundled stdlib copy (divergent SdnValue API)

**Status:** CLOSED — projected from `bug_db.sdn` status `closed` on 2026-12-11; this record had no Status line.

## Closed 2026-09-13 — `std.sdn.*` now resolves to the canonical Int-API SdnValue

- **measured** Binary: Rust seed `bin/simple` v1.0.0-rc.1 (16,347,136 bytes, 2026-09-02), Windows host.
- **measured** The entry's fence is now inverted: `use std.sdn.value.{SdnValue}` + `print(SdnValue.Int(5))` succeeds, while `SdnValue.i32(5)` fails with `unknown variant or method 'i32' on enum SdnValue (declared variants: Null ...)`. The reported defect (canonical `Int` unreachable) no longer reproduces.
- **inferred** The stale bundled copy `src/compiler_rust/lib/std/src/sdn/value.spl` still exists on disk, but resolver precedence no longer prefers it, so the user-visible divergence is closed; deleting the bundled copy remains a separate bootstrap-owner decision.

**Date:** 2026-06-30
**Severity:** Medium — latent. Any code importing `std.sdn.value` / `std.sdn.parser`
silently gets the seed-bundled SDN module, whose `SdnValue` has a DIFFERENT,
older variant set (`bool`/`i32`/`f32`/`text`, no `Int`/`String`/`Float`/`Bool`).
A `match v: case SdnValue.Int(i)` then fails with "unknown variant or method
'Int' on enum SdnValue", even though the canonical `SdnValue` clearly has `Int`.
**Component:** module path resolution — `interpreter_module/path_resolution.rs`.

## Two divergent copies of the SDN stdlib

| Path | `SdnValue` variants | Reached by |
|------|--------------------|-----------|
| `src/lib/common/sdn/value.spl` (canonical, live) | `Null Bool Int Float String Array Dict Table(headers:,rows:)` | `use std.common.sdn.value` |
| `src/compiler_rust/lib/std/src/sdn/value.spl` (seed-bundled, STALE) | `Null bool i32 f32 text Array Dict Table(pos 3-tuple)` | `use std.sdn.value` |

`path_resolution.rs:666` lists `src/compiler_rust/lib/std/src` ahead of the
other std roots, and there is NO `std.*` root mapping to `src/lib/common`, so
`std.sdn.*` ONLY ever finds the bundled stale copy. No active `src/lib` /
`src/app` code uses the bundled `i32` API; 10+ files use the canonical `Int`
API (imported via `std.common.sdn.*`).

## Reproducer

```simple
use std.sdn.value.{SdnValue}
fn main():
    print(SdnValue.i32(5))   # OK   — bundled-only variant resolves
    print(SdnValue.Int(5))   # FAIL — "unknown variant or method 'Int'"
```

## Workaround (LANDED)

`test/01_unit/lib/common/roundtrip_spec.spl` now imports the canonical path
`std.common.sdn.{parser,value}` instead of `std.sdn.*`. That is the correct path
for the live Int-API SDN module.

## Proper fix (not done — needs a design call)

The two SDN stdlibs have genuinely diverged (different value model). Either:
- reconcile / delete the stale bundled `src/compiler_rust/lib/std/src/sdn/*`
  if it is no longer needed for bootstrap, or
- make `std.sdn.*` resolve to the canonical `src/lib/common/sdn` for non-seed
  runs (resolver precedence), or
- formally deprecate `std.sdn.*` in favour of `std.common.sdn.*`.
Touching the bundled copy or resolver order risks the bootstrap path, so this is
deferred to a deliberate change.

## Behavioral re-verification 2026-11-25 (work/p2w2-aa-20261125, Windows host)

Re-ran the fence at release/1.0.0 HEAD (`8aa26f51e72`) with the pinned tracked
Rust seed (`SIMPLE_LIB=src bin/simple.exe run`, seed v1.0.0-rc.1):

- `use std.sdn.value.{SdnValue}` + `print(SdnValue.Int(5))` — **succeeds**
  (prints the enum value; no "unknown variant" error).
- `print(SdnValue.i32(5))` — **fails** with
  `unknown variant or method 'i32' on enum SdnValue (declared variants: Null, Bool, Int, Float, String, Array, Dict, Table, ...)`.

This matches the 2026-09-13 closure exactly: `std.sdn.*` resolves to the
canonical Int-API `SdnValue`; the stale bundled `i32` variant set is
unreachable. Closure confirmed behaviorally on this host.
