import OwnershipFlow.Core

/-! FV-MOVE-01: Fallible ownership transfer commits one owner or preserves the original. -/
namespace OwnershipFlow.FallibleTransfer

abbrev OwnerId := Nat
abbrev ResourceId := Nat

structure TransferState where
  resource : ResourceId
  owner : OwnerId
  ownerCount : Nat
  deriving DecidableEq, Repr

inductive TransferResult where
  | committed (state : TransferState)
  | rolledBack (state : TransferState)
  deriving DecidableEq, Repr

def fallibleTransfer (s : TransferState) (dst : OwnerId) (succeeds : Bool) : TransferResult :=
  if succeeds then
    .committed { resource := s.resource, owner := dst, ownerCount := s.ownerCount }
  else
    .rolledBack s

def resultState : TransferResult → TransferState
  | .committed s => s
  | .rolledBack s => s

/-- FV-MOVE-01: A fallible transfer always preserves the unique-owner count. -/
theorem fallible_transfer_preserves_conservation (s : TransferState) (dst : OwnerId)
    (succeeds : Bool) (huniq : s.ownerCount = 1) :
    (resultState (fallibleTransfer s dst succeeds)).ownerCount = 1 := by
  cases succeeds <;> simp [fallibleTransfer, resultState, huniq]

/-- FV-MOVE-01: A succeeding transfer atomically commits ownership to the destination. -/
theorem fallible_commit_transfers_to_dest (s : TransferState) (dst : OwnerId) :
    (resultState (fallibleTransfer s dst true)).owner = dst ∧
    (resultState (fallibleTransfer s dst true)).resource = s.resource := by
  simp [fallibleTransfer, resultState]

/-- FV-MOVE-01: A failing transfer preserves the original owner and resource verbatim. -/
theorem fallible_rollback_preserves_source (s : TransferState) (dst : OwnerId) :
    fallibleTransfer s dst false = .rolledBack s ∧
    (resultState (fallibleTransfer s dst false)).owner = s.owner := by
  simp [fallibleTransfer, resultState]

/-- FV-MOVE-01: Either the destination exclusively owns the resource or the original does. -/
theorem fallible_transfer_exclusive_outcome (s : TransferState) (dst : OwnerId)
    (succeeds : Bool) (huniq : s.ownerCount = 1) :
    (resultState (fallibleTransfer s dst succeeds)).ownerCount = 1 ∧
    ((resultState (fallibleTransfer s dst succeeds)).owner = dst ∨
     (resultState (fallibleTransfer s dst succeeds)).owner = s.owner) := by
  cases succeeds with
  | true =>
    simp [fallibleTransfer, resultState, huniq]
  | false =>
    simp [fallibleTransfer, resultState, huniq]

end OwnershipFlow.FallibleTransfer
