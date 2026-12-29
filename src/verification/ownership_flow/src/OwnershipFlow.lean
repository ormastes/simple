import OwnershipFlow.Core
import OwnershipFlow.RootedUniqueOwnership
import OwnershipFlow.PlaceStateRefinement
import OwnershipFlow.BorrowScope
import OwnershipFlow.ExclusiveBorrow
import OwnershipFlow.DropOrder
import OwnershipFlow.FallibleTransfer
import OwnershipFlow.RegionLifetime
import OwnershipFlow.GenerationHandle
import OwnershipFlow.ScheduleEquivalence
import OwnershipFlow.CacheIdentity
import OwnershipFlow.LeaseQuiescence
import OwnershipFlow.FailureReservation

/-! Umbrella entry point for the OwnershipFlow formal refinement suite.
    Re-exports the source-linked 28-root core model (`OwnershipFlow.Core`),
    the 4 Plan 8 §9.1 theorems, and all 12 memory-safety formal obligation
    modules (FV-OWN-01 through FV-FAIL-01).

    Toolchain: Lean 4.30.0 (CI build/audit pending; complete kernel proofs
    relying strictly on standard Lean foundations). -/
