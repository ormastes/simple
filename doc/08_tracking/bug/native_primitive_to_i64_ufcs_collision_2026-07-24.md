# Native primitive `to_i64` collides with imported custom methods

**Status:** OPEN (P1; the own `to_i64` of an enum value in a variable gives an address; see the last section)

## Reproduction

The native Aetheric Web renderer archive contains three unresolved references
to:

```text
lib.nogc_sync_mut.failsafe.core.LogLevel.to_i64
```

The callers are scalar conversions in Engine2D `draw_ir_adv` and `glyph`.
Adding `src/lib/nogc_sync_mut/failsafe/core.spl` as an explicit native-build
source does not emit the method into the entry closure and does not change the
link failure. Current MIR lowering has no complete primitive `to_i64` owner
path, so generic method resolution can bind an unrelated imported method with
the same leaf name.

## Rejected repair

The three-cycle candidate added a primitive-first MIR cast and then repaired
receiver caching and inferred-text detection. High-capability review rejected
integration:

1. the primitive probe was not restricted by `MethodResolution`, so an
   integer-shaped enum or trait receiver with missing HIR type could bypass a
   resolved custom `to_i64` method and expose its storage value;
2. detecting inferred text only prevented the cast—it did not replace a stale
   imported resolution with the real text parse-to-`Option` owner; and
3. direct x86-64/AArch64 native selectors currently lower MIR `Cast` as a
   register move, so including `f32`/`f64` would not perform the numeric
   truncation provided by LLVM/Cranelift.

The shared prelowered receiver reuse was accepted: it prevents duplicate
evaluation in instance, trait, free-function, and unresolved dispatch. That
piece alone is insufficient to fix the collision.

## Required semantic regression

Replace the source-substring test with one native fixture that:

- imports the colliding `LogLevel.to_i64`;
- proves a side-effecting primitive receiver converts once;
- proves resolved enum instance and trait methods return sentinel values, not
  discriminants;
- proves inferred valid and invalid text return `Some(value)` and `None` and
  evaluate the receiver once;
- covers Bool, Char, unsigned high-bit values, and positive/negative
  fractional floats on every enabled native backend; and
- inspects the emitted object/archive to reject any `LogLevel.to_i64`
  reference from primitive Engine2D call sites.

The next implementation must first gate primitive recovery to the exact
resolution states it can safely override, then repair stale text resolution at
its owner. Floats must remain excluded until each selected backend performs a
real numeric conversion.

## Resume gate

After the focused native fixture passes, build an exact-current pure-Simple
Stage 3 compiler and run the remaining Aetheric producer cycle once:

```sh
SIMPLE_BIN=/absolute/path/to/exact-current-stage3-simple \
BUILD_DIR=build/aetheric-host-web-gui-current \
AETHERIC_HOST_WEB_GUI_PROOF=build/aetheric-host-web-gui-current/aetheric-host-web-gui.env \
sh scripts/check/produce-aetheric-host-web-gui-evidence.shs
```

Only if the producer completes may the admission wrapper run. Do not add a
`LogLevel` object manually, add a raw runtime alias, rename feature call sites,
or treat the existing partial artifacts as evidence.

## 2026-07-25 semantic-fixture cycle

Added `test/03_system/native/primitive_to_i64_collision.spl`, which imports
the colliding `LogLevel` and checks custom enum/trait ownership, once-only
evaluation, high-bit unsigned/bool/char conversion, and text parsing.

One isolated full bootstrap produced verified Stage 3
`833fa212bd79e7ad1b7c15028248465899327bcae5e95d402f1741ac54a283b1`;
its optional Stage 4 was killed by signal 9. A refined pure-Simple rebuild
produced verified Stage 3
`6689d942d79fc9d43cae8af34ef1b9dbc4c356e39c6abf575a184234a3f47aa4`.
Both candidate fixture builds linked cleanly and had no undefined
`LogLevel.to_i64` symbol, but execution returned code `4`: the side-effecting
`u8` receiver did not convert to `255`. The two recovery candidates were
rejected and removed because they did not satisfy the semantic fixture.

The three-cycle cap is exhausted. Resume by inspecting the emitted
HIR/MIR/LLVM for `probe.next_u8().to_i64()` from the retained isolated cache
`build/wm-to-i64-bootstrap/native_cache`; do not retry the same cast guards.

Grammar note from the 2026-07-25 resolver repair: the bootstrap discovery
parser rejects an assignment whose expression begins on the following line
(`Unexpected token: expected expression, found Newline`). Keep the numeric
conversion-name predicate on the assignment line until that grammar gap has
its own focused parser fix.

## 2026-07-25 native-entry disassembly and rejected root-fix series

The retained Mach-O binaries prove this is wrong method dispatch, not integer
extension. Immediately after `ReceiverProbe.next_u8` returns `0xff`,
`_spl_main` loads and calls
`_nogc_async_mut__failsafe__core__LogLevel_dot_to_i64`, then compares that
result with `0xff` and returns fixture code 4.

Three coordinated candidates were built through verified pure-Simple Stage 3:

1. declared Call/MethodCall result propagation plus unresolved integer MIR
   recovery;
2. an Infer numeric-conversion guard before UFCS;
3. embedded-symbol lookup across bootstrap-rekeyed impl functions.

All three produced the identical call sequence and fixture code 4. The final
verified Stage 3 hash was
`0562527f550b52334422d943cdd426cf0d095eac56e10679728080574228529a`.
Every candidate compiler change was removed. The next session must add a
targeted trace inside the native-entry/flat-HIR pipeline and retain its
HIR/MIR artifact; do not retry semantic-resolver or post-owner cast guards
without proving that path executes for this entry.

## Addendum 2026-11-10 & 2026-12-08 (lane goal-a2-v6)

- Confirmed 2026-11-10 fix landed in `src/compiler/35.semantics/resolve_strategies.spl:46,336` (`primitive_intrinsic_method_name_v1` so `MethodResolver.try_ufcs` declines primitive-receiver intrinsic conversions).
- Re-verified on ARM64 Linux (`--mode=interpreter`):
  - `test/01_unit/compiler/35.semantics/primitive_receiver_intrinsic_ufcs_precedence_spec.spl`: `6/6` PASS
  - `test/01_unit/lib/primitive_conversion_ufcs_precedence_spec.spl`: `4/4` PASS
- Synced doc status to `fix-implemented-verification-pending` (`wait-verify`): Stage 2/3 `native-build` + execution of `test/03_system/native/primitive_to_i64_collision.spl` remains pending.


## Native Verification Addendum (2026-12-17, `carbon-bugclose-20261217`, `linux_aarch64`)

- **Verdict:** Remains `verification_pending` on `dd6ad615d4f` (do not close).
- **Unit specs (`SEED`, `7822808ad2d75b96`):**
  - `test/01_unit/compiler/35.semantics/primitive_receiver_intrinsic_ufcs_precedence_spec.spl`: `6 total, 6 passed, 0 failed`
  - `test/01_unit/lib/primitive_conversion_ufcs_precedence_spec.spl`: `4 total, 4 passed, 0 failed`
- **Native build (`STAGE2-8056804`, `519d0a7279b1594d`) of `test/03_system/native/primitive_to_i64_collision.spl`:** **FAILED**:
  - Default mode: HIR lowering error `E-CHAR-INT-CONTEXT: a char has no integer value (\`to_i64\`) at 51:21` (promoted to error under ADR-005 `173d57f74cc`).
  - With `SIMPLE_CHAR_INT_CONTEXT=warn`: HIR lowering passed (`2/2`), then MIR lowering failed at `56:8` (`valid.unwrap_or(0)` where `val valid = "42".to_i64()`): `MIR lowering error: unresolved method call: unwrap_or route=runtime-fallback key=::unwrap_or owner= struct_method_syms=no record_instance_method=n/a lookup_method_in_type=no (receiver_has_type=false receiver_type_kind=-1)`.

## 2026-12-22 verification (linux_x86_64)

Returned to open. Native-build of the reproducer test/03_system/native/primitive_to_i64_collision.spl still fails: by default with E-CHAR-INT-CONTEXT at 51:21 (the fixture calls to_i64 on a char, which is now forbidden), and with SIMPLE_CHAR_INT_CONTEXT=warn with MIR unresolved method call: unwrap_or. The original UFCS collision is therefore not reached natively.

Compiler source `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`; details in `doc/08_tracking/evidence/rel100_bug_verify_2026-12-22.md`.

## 2026-12-24: reopened, no import is needed

```
val own = Own.B          # enum Own has fn to_i64: A gives 7, B gives 8
print own.to_i64()       # native: an address, exit 0; right: 8
```

Linked runs of `test/fixtures/repro/vpclean_r2d/imported_enum_method/main.spl`, release sources and two Stage 2, LLVM and Cranelift;
the numbers are in the row. `Own.B.to_i64()` is right. Cause, found and measured by lane C1 of the compiler session, not by this lane: in method_calls_literals.spl a receiver whose type is not known there is taken as text for the names of the text methods; structs, lists and numbers are excluded, enums are not. Wrong by their measurement: to_i64, to_int and trim on an enum variable, a parameter, a loop variable and a match payload. Right: the same enum as a field or a list element; to_i32, to_f64, to_text, len, unwrap and others; structs and classes everywhere. The repair of 2026-11-10 (primitive_intrinsic_method_name_v1) is in another place, never covered this form and is still in the source: a new cause with the same symptom.
