# Descriptor output import closure — 2026-12-03

**Status:** Source implementation; actual self-hosted compiler qualification remains open.

## Evidence and design

The retained Linux P1 M10 diagnostic (source `c1ed5d78`) emitted eight source modules (81,391 bytes) and 138 unresolved object symbols; only 25 were entry-forward reachable. Broad filesystem, path, mmap and environment operations are not required for a borrowed output descriptor. This is diagnostic evidence, not a linked release image or a startup claim.

The existing checked descriptor byte-write operations are a leaf capability. Move their exact implementations and packed-byte conversion helper to `std.nogc_sync_mut.sffi.descriptor_write`. Preserve raw descriptor validation, empty spans, signed partial-write return, write-all failure, synchronous ownership and checked packed-buffer conversion. The broad `fs` module remains a compatibility re-export, just as existing CLI arguments use a narrow owner. Migrate the two real protocol output call sites and migration map to the leaf; do not special-case the benchmark or change existing fs application imports.

## Acceptance and remaining TODO

- REQ-OUTPUT-LEAF-01: direct and compatibility paths expose the same operations and return values. Extend `test/02_integration/io/file_write_span_abi_spec.spl` to exercise both routes with generic and packed storage, exact NUL/high-byte data, invalid descriptors and read-only failures; current integrated execution remains pending admitted compiler.
- REQ-OUTPUT-LEAF-02: leaf imports no filesystem/host path module directly. A diagnostic isolated output fixture using the leaf must be compared with an equivalent legacy import under the same retained producer; compare source and object closure, not timing if product runtime unavailable.
- TODO: the public fs facade retains its existing broad module closure when callers intentionally import it. Demand-based compilation must preserve initialization, alias and exported-symbol semantics; migrate ordinary selected output users to the leaf rather than change the benchmark's existing public import.
- TODO: qualify native Windows and Linux protocol writing and the full build/startup matrix after a current self-hosted compiler is admitted; record actual linked closure and timings. No promise of Go parity follows from this source change.
