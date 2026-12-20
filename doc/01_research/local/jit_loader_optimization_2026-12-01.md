# Local research

The user's complete source-grounded review is preserved in the
[architecture document](../../04_architecture/compiler/optimization/simple_jit_loader_shared_linker_optimization_2026-12-01.md),
including pinned evidence R00–R44. Astra independently reviewed the first-slice
owners at `ff25730c46f64d6198a15596eacd6f9ca413fb65`. The sparse lane's earlier
review base was `2cabf707dd7f6e6ed023117cf544e4c10ef5cfec`; the relevant owners
were unchanged between these two revisions.

The loader previously scanned every code symbol for each relocation. Existing
callers build symbol arrays but do not promise ordering, so an indexed path must
validate ordering/disjointness and retain the original scan on other inventories.
The scan has a legacy empty-name sentinel behavior that must not change here.

Two JIT consumers built a separate variable-fact array and copied its contents
into profile facts. Sharing an append helper removes that construction path
without new analysis or a semantic rewrite. Existing source-pattern and proof
default defects remain open and are documented in the supplied plan.

The code PR parent is `f538ac35fd5d14e9c8d0fb1981e38c50b6dbb22b`;
the two touched source owners were unchanged at that integration point.
