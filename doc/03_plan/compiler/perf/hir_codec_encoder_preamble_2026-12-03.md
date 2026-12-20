# HIR codec encoder preamble design

Release revision cf0e00d6fc5b79b28a0ec46e73f6876b6d5f35c5 has 100 copies each of the nil, heap well-formedness, heap registration and traversal-entry checks, and 970 writer failure boundaries. The second stage3-b log epoch recorded 19.636 seconds of HIR progress for compiler.hir.generated.hir_codec. This interval measures the whole module. Savings from extracting the preamble have not been measured.

Change the encoder emitter in src/app/compiler_schema/codec_gen.spl. Retain the owning generated module, entry point signatures, declaration names and traversal order. Start with the three reference checks only. Leave traversal entry and exit local until their balance has an independent behavioral test. Each generated encoder would pass the unchanged node reference and its declaration name to a private validator. Construct each current rejection string only on its failing branch. First verify that passing the reference to a shared helper preserves raw reference identity, across both class and enum encoders. If the type system boxes or coerces the reference, discontinue this extraction.

Before editing, run the pinned revision's schema generator twice in clean temporary worktrees. Require matching HIR codec bytes against the tracked output, and inspect changes to every additional generated file. After changing the emitter, repeat both generations and check that the only output changes are the private validator and the expected call substitutions. Keep all 970 existing writer failure boundaries. Do not add a runtime per-field dispatch or build successful-path error strings.

Use the canonical integrated codec specs for nil, malformed, unregistered, previously rejected, traversal-budget and valid-node roundtrips. Assert the same first rejection reason and encoded bytes using representative class and enum producers. For malformed inputs, use the existing codec safety fixtures. Compare HIR and MIR compilation intervals for the codec file on matched parent and candidate compilers, cache state, runtime, workload and flags. Also compare valid-node encoder throughput to detect added call overhead. No candidate or performance claim before these controls run.

## Evidence to collect

- [ ] Reproduce the pinned generator output. Record compiler identity, command, parent hash and both generated file hashes.
- [ ] Run the existing HIR codec roundtrip, reader-budget and writer-audit specs on the baseline and candidate. Extend behavioral coverage for any missing first-error case.
- [ ] Record separate parent and candidate HIR and MIR timings and encoder throughput. Attach raw receipts and matching workload identities before deciding whether to adopt the change.
