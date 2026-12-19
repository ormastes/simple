# Seed HIR: `[u8]` rejected into `[i64]` slot inferred from `text.bytes()` (`cs_main.spl` `#18477`)

**Status:** CLOSED (P3)
**Resolution:** Intentional seed diagnostic (`reject_array_element_mismatch_at` in `src/compiler_rust/compiler/src/hir/lower/module_lowering/function.rs:609`); `cs_main.spl` updated to `var chunk: [u8] = replay.bytes()` in PR #18477 (`521908b45db`).

## Symptom

Unannotated `var chunk = replay.bytes()` inferred `[i64]` (because `text.bytes()` returns `[i64]` in `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs:3905`), so a subsequent assignment `chunk = terminal_read_stdin_timeout(...)` (`[u8]`) triggered `error[E1003] type mismatch: the assignment target is declared as [i64] but receives [u8]; arrays do not convert element types, build a new array with .map(\x: x as i64)`.

## Verification

Verified at `3f2c6fbd5ae6c8b8398c120e80afb90a76a15fa5` on rebuilt bootstrap seed (`/tmp/carb-hi-H1-target/bootstrap/simple`, sha256 `01533eebc68f236fdebeaa0aa26946a744f1fbfa64837eddbfdb4c8dc3353c47`):
- `test/01_unit/compiler/hir/text_bytes_word_array_slot_spec.spl`: 2/2 passed (confirms intentional `E1003` mismatch on unannotated `[i64]` slot and clean compile with `var chunk: [u8] = "abc".bytes()`)
- `test/01_unit/compiler/hir/text_bytes_word_array_slot_prevention_spec.spl`: 2/2 passed (confirms `[u8]` into `[i64]` parameter slot is rejected and `.map(\x: x as i64)` succeeds)
