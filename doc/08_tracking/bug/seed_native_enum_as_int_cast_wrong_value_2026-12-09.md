# Rust seed native-build: `enum as <int>` gives a pointer, not a number

- **Date:** 2026-12-09
- **Severity:** high (silently wrong value; reached from `src/compiler` and `src/os`)
- **Status:** open (owner decision needed on the discriminant rule)
- **Found by:** the object-cache warm-vs-cold probes (row 5 of
  `seed_native_cross_module_wrong_values_found_by_cache_probes_2026-12-09.md`,
  which filed it as a cross-module bug; it is not one).
- **Component:** Rust seed HIR/MIR lowering of `Cast` from an enum value
  (`src/compiler_rust/compiler/src/hir/lower/expr/operators.rs` `lower_cast`).

## What happens

```
enum Mode:
    A = 1
    B = 2

fn consume() -> i64:
    return Mode.B as i64
```

A cold cranelift native build prints a pointer-sized value that changes from
build to build, in ONE module as well as across modules, with or without the
`= N` discriminants. `lower_cast` emits a plain `Cast` of the variant's heap
word; nothing maps a variant to a number:

- the seed's runtime discriminant is a hash of the variant NAME
  (`MirLowerer::enum_variant_discriminant` = `hash_variant_discriminant`);
- a declared `= N` (`EnumVariant::discriminant` in the parser AST) is read by
  nothing in HIR, MIR or codegen;
- the interpreter (`interpreter/expr/casting.rs`) returns the variant's
  ORDINAL position and ignores `= N` (0 for an enum it cannot find).

## Why it is not a compile error

The repair rule for this lane was "fix it if small, otherwise make it a
compile error". A compile error would break code the seed compiles today, so
it was not added. The cast is in use (grep census, 2026-12-09):

| site | form |
|---|---|
| `src/compiler/kernel_plugin_adapter/codec.spl:41` | `CompilerDriverKpfStatusV1.Closed as u64` (literal variant) |
| `src/compiler/kernel_plugin_adapter/codec.spl:32` | `result.status as u64` (enum-typed value) |
| `src/os/userlib/system.spl:17,39,64` | `SysInfoKind.Memory as u64` etc. (literal, explicit `= N`) |
| `src/os/userlib/log.spl:32` | `level as u64` (`LogLevel` value) |
| `src/lib/nogc_sync_mut/db/dbfs_engine/raw_nvme_arena.spl:239` | `class as i32` (`StorageClass` value) |

The opposite direction, `raw_status as CompilerDriverKpfStatusV1`
(`codec.spl:43`), has the same root.

## What a fix needs

1. The rule: declared `= N`, else previous + 1 from 0 (C/Rust), or the
   ordinal (what the interpreter does). They differ only when an enum mixes
   explicit and implicit values or declares non-ordinal ones. The
   self-hosted compiler's spec already implies the first rule:
   `doc/06_spec/02_integration/compiler/enum_discriminant_adapter_spec.md`
   item 2 expects `A = 2 + 3; B; C = 6` to report the collision `B / C = 6`,
   i.e. declared `= N`, otherwise previous + 1. The interpreter's ordinal
   disagrees with it. **Owner decision** (to confirm, not to invent).
2. Per-enum variant values carried into HIR for local enums (`register_enum`)
   and imported ones (`import_loader` Enum arm; `global_enum_defs` carries no
   values).
3. `lower_cast`: a literal variant folds to its constant; an enum-typed value
   lowers `rt_enum_discriminant(v)` and selects the value whose variant-name
   hash matches. The `int as Enum` direction needs the inverse table.
4. Red tests: single-module and cross-module, literal and value forms, with
   and without `= N`, in
   `src/compiler_rust/compiler/src/pipeline/native_project/cross_module_value_tests.rs`
   (its `cold` helper builds and prints `cons__consume()`; the reproduction
   above is the single-module fixture).
