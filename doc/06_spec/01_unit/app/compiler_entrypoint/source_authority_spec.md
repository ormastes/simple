# Native-build canonical source authority

Executable: `test/01_unit/app/compiler_entrypoint/source_authority_spec.spl`.

The Git fixture admits parent generation G, republishes an identical source row vector
under generation G+1, and checks that the inherited authority still opens exact G.
Substituting the new generation with the old digest must fail; restoring the
original fields reopens G and leaves CURRENT on G+1. The source identity, byte
count and content digests are compared across both rows. Other scenarios cover
partial/corrupt source bindings, fixed root selection and read-cache lifetime.

This is a source-level regression oracle; native end-to-end worker receipts must
still be obtained from a rebuilt producer before claiming qualification.

The composed worker admission is also called with a valid typed policy handoff, actual closure+parse-shard argv, and no request fields or optional role markers. The expected refusal must preserve the original parent authority and the exact bytes of the later CURRENT pointer.


The scoped refresh case publishes production-format request A and its actual
selection against the fixture's admitted generation G. After CURRENT advances
to G+1 with identical source rows, scoped refresh detaches A's four inherited
transport fields, publishes request B, retires only B, and restores A's exact
transport fields. The original request is reopened by its original SHA using
the actual request reader, and its selected records are reauthenticated. This
proves immutable A survives; CURRENT remains on G+1 (no rollback is claimed).
