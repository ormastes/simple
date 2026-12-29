# Inspect ownership-flow transfer and branch behavior

**Status:** authored manual; executable Simple scenarios verified on the Rust bootstrap seed interpreter (14/14 PASS); Lean 4.30.0 CI proof build and Stage-4 self-hosted runtime replay remain pending.

**Executable specification:** `test/00_formal_verification/compiler/ownership_flow_transfer_refinement_spec.spl`.
**Related unit specs:**
- `test/01_unit/compiler/borrow/ownership_flow_spec.spl` (22/22 PASS on seed interpreter)
- `test/01_unit/compiler/borrow/ownership_large_array_and_loan_filter_spec.spl` (6/6 PASS on seed interpreter)

**Requirement:** FV-OWN-02 model refinement subset and companion 12-obligation Lean suite (FV-OWN-01 through FV-FAIL-01).
**Formal evidence:** `src/verification/ownership_flow/source_bindings.sdn` is refreshed to `ff2987435fdb126cef5753bb649df1830ec87843` with exact SHA-256 digests for `ownership_flow.spl`, `borrow_graph.spl`, and all 15 `.lean` files (115 theorems, 115 `#print axioms` entries in `OwnershipFlow/Audit.lean`, 0 trust-bypass hits). Lean 4.30.0 is not installed on this host, so CI build/axiom audit remains pending. See `doc/03_plan/release/1.0.0/ownership_flow_formal_refinement_2026-11-06.md` for precise boundaries.

## Scenarios

1. Move two separate fields. Both remain in maybe-moved state, and repeating the second move does not duplicate it.
2. Reinitialize one field after a whole-object and two-field move. Only that covered field revives; the ancestor and sibling hazards remain. Reinitializing the whole object clears all remaining hazards.
3. Compare two symbolic array indices and two different constant indices. Symbolic indices may alias and cannot definitely revive a move; distinct constant elements do not overlap.
4. Read a different base and then a moved field through the real solver. The unrelated read succeeds; exactly the moved-field read reports its actual point.
5. Join two reachable branches in either successor order. A move from one predecessor remains a hazard at the joined read.
6. Write through a moved ancestor and then replace the exact moved owner. The descendant write fails; exact replacement followed by revival permits a later read.
7. Terminate the moving branch before the join. Its move does not contaminate the surviving branch's valid read.
8. Set the solver work budget to zero. Analysis fails explicitly instead of treating an incomplete check as success.
9. Double-move a moved field and read the containing owner. Both hazards are reported at their exact program points (`FV-OWN-02`).
10. Write and revive a symbolic index with the same index local after moving it. The symbolic write is non-definite, so the following read is still rejected (`FV-OWN-02`).
11. Populate >8 moved locals to trigger `OwnershipBlockState` indexing, revive an unrelated local, write through a moved owner's field, and read the moved owner. Indexed lookup refines linear transfer and reports both errors (`FV-OWN-02`).
12. Exercise the production `kind_conflicts_with` matrix for `Shared`, `Mutable`, and `Unique` borrows. Only `Shared`/`Shared` is compatible (`FV-BOR-02`).
13. Mutate the CFG with a missing entry block, duplicate point owner, missing edge target, and dangling event point. Each mutation fails closed explicitly (`FV-OWN-02`).
14. Run the same move-then-read across 32-block (FIFO queue) and 33-block (reverse postorder) CFGs. Both solver paths report the identical diagnostic at the terminal read point (`FV-OWN-02`).

## Lean 4.30 Obligation Modules

| Obligation | Module | Theorems |
|---|---|---:|
| Core 28-root model + Plan 8 §9.1 | `src/OwnershipFlow/Core.lean` | 32 |
| FV-OWN-01 | `src/OwnershipFlow/RootedUniqueOwnership.lean` | 10 |
| FV-OWN-02 | `src/OwnershipFlow/PlaceStateRefinement.lean` | 15 |
| FV-BOR-01 | `src/OwnershipFlow/BorrowScope.lean` | 6 |
| FV-BOR-02 | `src/OwnershipFlow/ExclusiveBorrow.lean` | 7 |
| FV-DROP-01 | `src/OwnershipFlow/DropOrder.lean` | 8 |
| FV-MOVE-01 | `src/OwnershipFlow/FallibleTransfer.lean` | 4 |
| FV-REG-01 | `src/OwnershipFlow/RegionLifetime.lean` | 6 |
| FV-HANDLE-01 | `src/OwnershipFlow/GenerationHandle.lean` | 5 |
| FV-PIPE-01 | `src/OwnershipFlow/ScheduleEquivalence.lean` | 5 |
| FV-CACHE-01 | `src/OwnershipFlow/CacheIdentity.lean` | 6 |
| FV-LEASE-01 | `src/OwnershipFlow/LeaseQuiescence.lean` | 5 |
| FV-FAIL-01 | `src/OwnershipFlow/FailureReservation.lean` | 6 |

These checks call actual production functions. Final closure requires Lean 4.30.0 CI proof/axiom verification and Stage-4 self-hosted runtime replay of all 3 ownership specs.
