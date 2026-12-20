# Native trait signature key prints the raw Option word of an array size

Date: 2026-11-30. Status: fixed in source; P4 confirmation pending (needs a compiler built from this source).

## Symptom

Phase 3a self-hosted compiler (frozen `be698e8279c`), P4 full-CLI build, shard route:

```
[ERROR] [mir-module-failure] module=os.compositor.host_compositor_core
incompatible native trait object signature:
lib.common.ui.compositor_backend_core::CompositorBackend for
os.compositor.host_compositor_core::HeadlessHostCompositorBackend:
method blit_pixels parameter 5: type
expected=array[222180223077425][int:32:false] actual=array[3][int:32:false]
```

at `host_compositor_core.spl:1312:42` and `:2782:59`. Both sides declare `pixels: [u32]`.

## Root cause

`native_trait_signature_type_key` (`src/compiler/50.mir/_MirLowering/native_trait_registration.spl`)
built the array arm as `"array[{size}][" + child + "]"`, where `size` is the `i64?`
payload of `HirTypeKind.Array`. Interpolating an Option in compiled Simple prints its
transport word. "No size" has two valid words:

| producer shape | word | example |
|---|---|---|
| literal `None` as the constructor argument | `3` (flat nil) | `hir_lowering/types.spl` `HirTypeKind.Array(lowered_elem, None)` |
| `None` held in a typed local first | heap handle (`0xca125d45cc31`) | generated `hir_codec.spl` decode: `var f_size: i64? = None` ... `HirTypeKind.Array(f_element, f_size)` |

By code reading, not observed directly: on the shard route a foreign trait's slots come from provider declarations
(`declaration_providers_v1.spl`, decoded by `hir_declaration_decoder_v1.spl` through
`hc_dec_hir_type`), while an impl in the module being lowered is read from its
in-memory HIR. The trait side carried the handle, the impl side carried `3`, and the
string compare rejected an identical signature.

The lane log shows the module was freshly lowered in that run (HIR progress
`succeeded` 827 -> 828 with `cached` unchanged at 116), which fits an in-memory impl side.

A sized array has the same defect: `Some(7)` printed a heap handle, not `7`.

## Evidence

P3a native (binary `p3p3-lane-20261128/build/phase3-a/simple`), probe program with an
enum payload `size: i64?` and the same interpolation:

```
lit=array[3] var=array[221387581355825] varsome=array[221387581356097] some=array[221387581356097] local=array[221387581355825]
FIXED lit=array[?] var=array[?] varsome=array[7] some=array[7] local=array[?] zero=array[0]
```

`if val o = size` (the encoder's test, `generated/hir_codec.spl`) is absent for both `None`
words and present for `Some(7)` on P3a native (`IFVAL lit=0 var=0 varsome=1 some=1 local=0`),
so the decoder cannot have produced `Some(nil)`; the heap word on the trait side is a `None`.

The first line is the old key shape, the second the fixed helper, both compiled by the
frozen P3a binary. Stage 2 prints the same pair of encodings.

Rust seed interpreter, diagnostic: `test/01_unit/compiler/50.mir/native_trait_array_size_key_spec.spl`
4 of 8 failed before the fix (`array[Option::None][int:32:false]`), 8 of 8 pass after. The
seed prints both encodings alike, so it cannot show the mismatch itself.

Not reproduced end to end: a two-module fixture on the per-file worker route passes MIR on
P3a in every HIR-cache mix, and the shard route refuses admission for a tiny fixture.
The provider-decode producer is identified by reading the code, not by a failing fixture.

## Fix

`native_trait_array_size_key(size)` renders `"?"` for a dynamic array and the unwrapped
length otherwise; the array arm calls it. The sibling consumers already test presence
(`abi_interface.spl` `optional_i64_text`, `data_semantic_type_identity_v1.spl`,
`generated/hir_hash.spl`) and are unchanged.
