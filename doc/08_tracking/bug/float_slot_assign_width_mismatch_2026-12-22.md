# Assignment stores a float with the value's width, not the slot's

Status: closed

Found 2026-12-22 while verifying `BUG-NATIVE-F32-INTERP-WIDENED-DIGITS-20261209`
on LLVM native. P1 (silent wrong value), Rust seed compiler.

```simple
var G: f32 = 1.0
fn main():
    G = G + 1.5          # f32 slot, f64 value
    var acc: f32 = 0.0
    acc = acc + 0.05
```

| case | want | JIT | Cranelift native | LLVM native |
|---|---|---|---|---|
| `f32` module global | 5.0 | 0.0 | 0.0 | 3.0 |
| `f32` local, `b = b + 1.5` | 3.5 | ok | ok | 0.0 |
| `f64` local assigned an `f32` | 2.5 | ok | ok | 1.0000002388842404 |
| `f32` assigned in an `if` / `match` arm | 4.0 / 5.0 | ok | ok | 0.0 |

`val`, arguments, returns, fields and arrays were right: they convert.
`HirStmt::Assign` did not. It typed the store with the value, so 8 bytes went
into a 4-byte slot (or 4 into 8).

Second defect, LLVM only: a constant initializer of an `f32` global was written
as `f32` bits, while this backend reads the slot as `f64` bits. It read as 0.0.

## Fix

- `lowering_core.rs` `convert_float_for_slot`: a `Cast` when the float widths
  differ; used by the local and global arms of `HirStmt::Assign`
  (`lowering_stmt.rs`).
- `llvm/backend_core.rs` `declare_globals`: an `f32` initializer is written as
  its `f64` word.

## Tests

- `src/compiler_rust/compiler/tests/float_assign_store_width.rs` (4)
- `f32_global_initializer_is_stored_as_its_f64_word` (`--features llvm`)
- `test/01_unit/compiler/jit/float_slot_assign_width_spec.spl`: 0/2 before, 2/2 after

## Closure

- **Closed:** `2026-12-22` (`wave3-lane16`, `allowed_common_global`) at `281ffe32a40cd575a29b23fbd61797b1e33b0a72` on rebuilt LLVM-23 Rust seed `54b8a10607f0438d74ca022099a329fcb4dd664d05558f03435d5aff7665750b`.
- **Verification:** `float_assign_store_width` 4/4 PASS, `f32_global_initializer_is_stored_as_its_f64_word` 1/1 PASS, 4-lane probe byte-identical across `interpreter`, strict `jit`, `cranelift` native, and `llvm` native (`global=5.0 local=3.5 wide=2.5 acc=1.0 if=4.0 match=5.0`), `float_slot_assign_width_spec.spl` `0/2` before -> `2/2` PASS after, `float_slot_assign_width_prevention_spec.spl` `2/2` PASS.
- **Evidence:** `doc/08_tracking/evidence/vp_close_wave3_lane16_2026-12-22.md`.

Not checked: whether the self-hosted backends have the same defect. The rc.78
Stage 2 refused every probe with `SCV-E-ADMISSION: source-inventory-scope-unsupported`.
