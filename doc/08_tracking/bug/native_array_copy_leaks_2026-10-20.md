# Native builds leak array copies: helper append, nested-element binding, nested-element argument; `flat`/`base` struct-field parse failure

- **Date:** 2026-10-20
- **Status:** open (codegen / runtime). The internal ELF linker carries `# workaround:` sites that name this record.
- **Seed:** `37b0735cf93c`, cranelift, core-c-bootstrap runtime, `SIMPLE_NATIVE_BUILD_RUST=1`

## Measurements

Each row is a native probe; its `.spl` sits under `test/fixtures/linker/multimod_scratch/` and was not committed. Growth is `process_hwm_kib` before and after the loop.

| pattern | loop | growth |
|---|---|---|
| `xs.push(v)` | 200k | +1.7 MB (fine) |
| `xs = xs.push(v)`, same scope | 200k | +1.6 MB (fine) |
| `fn add(b: [i64], v) -> [i64]: var c = b; c = c.push(v); c` called as `xs = add(xs, v)` | 20k | **+1.6 GB** (copy per call, never freed) |
| `val r = rows[0]` on `[[i64]]` (100k elements) | 2000 | **+1.5 GB** (deep copy per binding, never freed) |
| `val h = holders[0]` (struct with an array field) | 2000 | +60 KB (fine) |
| `rows[0][i]` read or `rows[0][i] = v` write | 2000 | ~0 (fine) |

Passing `contents[k]` (a nested element) as a call argument behaved like the `val` binding and copied the whole section per call.

## Parse bug

A struct constructor argument named `flat` or `base`, for example `_GcState(flat: flat, base: base, ...)`, fails in native-build discovery with `function arguments: expected Comma, found Colon`. The interpreter accepts it.

## Effect on the internal linker

Full cranelift CLI link (2793 objects, 2.3M relocations) with the native driver:

- Before the workarounds, it was OOM-killed at 16 GB in section GC.
- After them, it links in **79 s at a peak RSS of 21.3 GB**.

Most of that peak is still per-record temporaries that are never freed:

| phase | approx. growth |
|---|---|
| relocation loop | +7 GB |
| ElfScanRef records | +3.7 GB |
| symtab | +2.4 GB |

A 153-module program now links in 1.2 s at 397 MB; it was 3.8 GB before.

## Workarounds (revert once fixed)

These sites accumulate into locals, extend with small fresh chunks, index nested arrays directly, and flatten per-object tables:

- `elf/elf_static_link.spl`: contents builder, relocation windows, symtab rows/entries, GOT/rela tables, symtab header patches
- `elf/tls_relax.spl`: batched TLS patches
- `elf/section_gc.spl`: flat live table, direct range indexing, renamed `marks`/`bases` fields
- `elf/synthetic_sections.spl`: `elf_rela_entry` and `elf_sym_entry` return chunks

## 2026-10-21 follow-up: packed byte arrays in the copy loop

The native local-array value-copy loop assumed every `rt_array_get` result was
an already-tagged slot word. That is false for packed `[u8]` arrays: their
getter returns a raw octet, so pushing it directly into the generic copied
array corrupts the element. The copy loop now dispatches only authoritative
U8 arrays through `rt_bytes_u8_at`, then boxes the octet with
`box_runtime_value` before `rt_array_push`; all other element types retain the
original bit-for-bit `rt_array_get` path. A parsed frontend/HIR/MIR regression
covers both U8 and non-U8 copies. Source changes are unbuilt and unverified.

## 2026-12-29 follow-up: section GC copied an object per live section

The table above lists `val h = holders[0]` (struct with array fields) as fine.
It is not always: the binding can copy the struct with all its arrays, and the
copy stays allocated. Who copies depends on the code generator, not on the
source (`section_gc.spl` is the same in all rows):

| `elf_section_gc` compiled by | input | before | after |
|---|---|---|---|
| shipped rc.87 (built by the Rust seed) | arm64 SimpleOS kernel, 2 modules | 634 MB at the start of the GC, 4.09 GB after 417 object copies, killed at 8 GB | not measured (needs a new binary) |
| Rust seed of 2026-12-29 | same kernel, whole link | 2.76 GB peak | 0.95 GB peak, same kernel bytes |
| lowering of this tree (LLVM) | 256 KiB object, 400 live sections | 193,868 KiB growth | under 2 MB |
| lowering of rc.87 (LLVM) | same kernel, `elf_boot_link` only | 352 MB peak, no copy | 352 MB |

`_GcState` now holds the objects and the symbol table once; its methods take
indices. Three loops of `elf_boot_link.spl` that copied an object per script
statement index the list as well (1.44 GB -> 0.95 GB of the second row). What is
left is mostly garbage of the relocation loop (about 0.6 GB), not object copies.
Spec:
`test/01_unit/compiler/linker/elf_section_gc_object_copy_memory_repro_spec.spl`.
The copies themselves are still a compiler defect (status unchanged).
