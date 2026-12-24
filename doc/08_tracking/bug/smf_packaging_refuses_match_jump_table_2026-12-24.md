# SMF packaging refuses relocated `.rodata`, probably a `match` jump table

- Status: OPEN
- Severity: P2
- Owner: `src/compiler/80.driver/smf_elf_parser.spl` (refusal), `src/compiler/70.backend/backend/llvm_backend_tools.spl` (object emission flags)

## Symptom

`ormastes/simple-caret-suite` CI, linux-x86_64, `simple-bootstrap-1.0.0-rc.83-linux-x86_64.spk`,
extra compile check of `tests/standalone_suite_check.spl`
(run https://github.com/ormastes/simple-caret-suite/actions/runs/51483394271, attempt 2):

```
[build] phase=smf_package state=failure unit_kind=modules done=0 total=76 ...
error: SMF part lib.common.process.observation_v4: SMF packaging keeps Code relocations only, but the object relocates non-code section .rodata.lib.common.process.observation_v4.pov4_clock_kind; its relocated constants cannot be represented in --mode=smf output
```

The program only has `use std.io_runtime`; the module arrives through that import.
On rc.81 the same check stopped earlier, at `extracted empty code section`
(fixed by #20119).

## Cause

`pov4_clock_kind` is a `match` on an `i64` with four dense arms and a default.
Dense integer matches are lowered to a switch, and LLVM can emit a switch as a
jump table: relocated code addresses in `.rodata.<function>`. SMF output keeps
only code relocations, so the packager refuses the module.

This is inferred, mainly from the section name; the object was not disassembled.
The function's shape alone does not explain it: the same module has other dense
integer matches before this one (from `pov4_packet_kind` on), and the error names
only one section. Relocated `.data.rel.ro*` sections are already accepted, so a
plain lookup table is less likely. `src/compiler/00.common/cache_contract/canonical_cache_codec_v1.spl`
already uses `if`/`elif` with the comment "to avoid emitting .rodata jump tables
in SMF", so the limit was known but not recorded.

## Effect

Any program compiled to SMF fails when a module it reaches has such a `match`.
User code cannot avoid it when the `match` is in the standard library.

## Fix

Every function compiled for an SMF part carries the LLVM attribute
`"no-jump-tables"="true"` (`llvm_ir_builder_set_no_jump_tables`, set around
`compile_module_for_smf_part_scoped_v1`). Native objects are unchanged.

An earlier version of this record suggested `-fno-jump-tables` for the clang
path. That does nothing here: it is a C frontend option and the input is IR.
Measured with clang 18.1.8, `-x ir`, x86_64 ELF, `-fPIC`, on a dense switch that
calls (jump table) and one that returns the addresses of private constants (lookup
table; with other pointers LLVM can use an absolute table in `.data.rel.ro`, which
SMF accepts):

| option | relocated `.rodata` left at `-O2` |
|---|---|
| none | jump table, `.Lreltable` |
| `-fno-jump-tables` | jump table, `.Lreltable` |
| `-mllvm -min-jump-table-entries=1000000000` | `.Lreltable` |
| `"no-jump-tables"="true"` attribute | none |

## Done when

The extra compile check of simple-caret-suite passes with a release candidate
that contains the fix, and a spec packages `lib.common.process.observation_v4` itself, not only a small
module with a dense integer `match`.
