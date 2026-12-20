<!-- codex-architecture -->
# Compact storage for ordinary byte arrays

**Proposed.** One-byte storage for ordinary `[u8]` repeats could reduce allocation and traversal costs in the sieve, UTF-8 and Adler-32 workloads. Enabling it requires a representation contract across compiler and runtime providers. Current whole-process timings do not isolate storage cost. [Array value ABI, §2](array_value_abi_contract.md) · [Adler-32 measurements](../../09_report/compiler/a09_native_stage2_20261206/README.md)

## Why the constructor cannot select the layout alone

At source `0180e9bf`, MIR's `lower_array_repeat` boxes the repeated value and calls `rt_array_repeat`. The element type is available there. Consumer and alias provenance are not. Existing hosted C and Rust runtimes expose array data and header pointers. The Rust heap flag byte already assigns bits to GC color, pinning, packed bytes, packed words, lazy words, repacking policy and packed floats. The width property proposed by the array ABI still requires separate rules for ordinary generic access.

The frozen hosted C runtime from `676eb35f` exhibited three observable differences in native controls. For every byte from 0 through 255, typed getters agreed across ordinary and explicit packed allocation. At 255, generic get returned 2040 on ordinary storage and 255 on packed storage. Negative repeat returned a nonnull empty array, while negative byte allocation returned null. For eight bytes with values 1 through 8, a pointer from `rt_array_data_ptr` exposed tagged words for the ordinary array and adjacent bytes for the packed array. A write of tagged 1600 at word index 1 through the ordinary pointer was visible as generic 1600 and typed 200.

## Admission and representation transitions

1. For a compiler-proven closed lifetime, admit compact storage only when every reachable consumer, alias, index operation and cleanup understands the layout. Unknown calls, exported headers, raw pointers and escaping returns require ordinary allocation unless interprocedural proof covers the recipient. Preserve existing repeat evaluation order and count behavior.
2. For an escaping handle, the collection owner would need a stable header and a way to distinguish the logical ordinary-array contract from explicit packed APIs. It must produce the provider's ordinary generic result and store arbitrary generic values with their full identity. Before the first incompatible write, pointer/header export or transfer to an unaware consumer, materialize ordinary slots under the same handle. After raw exposure keep ordinary storage for the handle's lifetime, respecting existing pointer invalidation rules on growth. If allocation failure or concurrent observation could change caller-visible behavior, select ordinary allocation up front.
3. Require an explicit versioned capability bound to the provider objects selected for the final artifact. Legacy or mixed providers use existing lowering. A compiler symbol declaration, the static element type and an opened archive each leave provider support unproven.

## Acceptance before changing default lowering

| Boundary | Required differential against ordinary repeat on each supported provider |
|---|---|
| Values and indices | All byte values, nonzero fill, negative/zero/one counts, overflow and allocation failure. Cover negative indices, both bounds and invalid handles under each provider's own error contract. |
| Generic mutation | Reads, writes, push/pop, growth, shrink, copy, concat and slice. Include tagged integers outside byte range, boxed values and references through aliases. Preserve generic bits, identity and GC reachability. |
| Escapes | Use typed and generic handles alternately. Write through an exported eight-byte-stride view and observe through aliases. Check OOM during conversion, retry, concurrent readers where supported and release exactly once. |
| Compiler and native artifact | Exercise interpreter, JIT and AOT; compare existing explicit packed APIs unchanged. Verify actual final provider binding, fallback using an older provider and held-out normal applications. Measure elapsed time and peak RSS against the same ordinary fixture. |

Provider owners include `src/runtime/runtime_native.c`, Rust's `runtime/src/value/collections.rs` and the pure-Simple runtime. GC flag ownership lives in Rust's `runtime/src/value/heap.rs` under `src/compiler_rust`. The repeat lowering lives in `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`. The capability, compiler proof and cross-provider qualification remain open.
