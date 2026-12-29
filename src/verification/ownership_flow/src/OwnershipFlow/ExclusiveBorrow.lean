import OwnershipFlow.Core

/-! FV-BOR-02: Exclusive borrowing prevents conflicting access and owner invalidation. -/
namespace OwnershipFlow.ExclusiveBorrow

open OwnershipFlow

inductive BKind where
  | shared
  | mutable
  | unique
  deriving DecidableEq, Repr

/-- Exact mirror of `kind_conflicts_with` in `borrow_graph.spl`. -/
def kindConflicts : BKind → BKind → Bool
  | .shared, .shared => false
  | _, _ => true

def isExclusive : BKind → Bool
  | .shared => false
  | .mutable => true
  | .unique => true

structure ActiveBorrow where
  place : Place
  kind : BKind
  deriving DecidableEq, Repr

def hasConflictingBorrow (active : List ActiveBorrow) (place : Place) (kind : BKind) : Bool :=
  active.any (fun b => conflicts b.place place && kindConflicts b.kind kind)

def borrowInvalidatesMove (active : List ActiveBorrow) (place : Place) : Bool :=
  active.any (fun b => conflicts b.place place)

def borrowBlocksMutation (active : List ActiveBorrow) (place : Place) : Bool :=
  active.any (fun b => conflicts b.place place)

/-- FV-BOR-02: Two shared borrows of overlapping places are compatible. -/
theorem shared_shared_compatible :
    kindConflicts .shared .shared = false := rfl

/-- FV-BOR-02: Every exclusive borrow conflicts with every borrow kind. -/
theorem exclusive_conflicts_with_any (a b : BKind) (h : isExclusive a = true) :
    kindConflicts a b = true := by
  cases a <;> cases b <;> simp_all [isExclusive, kindConflicts]

/-- FV-BOR-02: Borrow-kind conflict is symmetric. -/
theorem kind_conflicts_symm (a b : BKind) :
    kindConflicts a b = kindConflicts b a := by
  cases a <;> cases b <;> rfl

/-- FV-BOR-02: An active exclusive borrow rejects any overlapping borrow request. -/
theorem active_exclusive_rejects_conflicting_borrow (active : List ActiveBorrow)
    (b : ActiveBorrow) (req : Place) (reqKind : BKind)
    (hmem : b ∈ active) (hexcl : isExclusive b.kind = true)
    (hov : conflicts b.place req = true) :
    hasConflictingBorrow active req reqKind = true := by
  apply List.any_eq_true.mpr
  exact ⟨b, hmem, by simp [hov, exclusive_conflicts_with_any b.kind reqKind hexcl]⟩

/-- FV-BOR-02: Any active borrow overlapping `place` prevents moving `place`. -/
theorem active_borrow_rejects_owner_move (active : List ActiveBorrow)
    (b : ActiveBorrow) (place : Place)
    (hmem : b ∈ active) (hov : conflicts b.place place = true) :
    borrowInvalidatesMove active place = true := by
  exact List.any_eq_true.mpr ⟨b, hmem, hov⟩

/-- FV-BOR-02: Any active borrow (including shared) prevents conflicting owner mutation. -/
theorem active_borrow_blocks_mutation (active : List ActiveBorrow)
    (b : ActiveBorrow) (place : Place)
    (hmem : b ∈ active) (hov : conflicts b.place place = true) :
    borrowBlocksMutation active place = true := by
  exact List.any_eq_true.mpr ⟨b, hmem, hov⟩

/-- FV-BOR-02: Reentrant exclusive borrow on the same place is rejected. -/
theorem reentrant_exclusive_borrow_rejected (active : List ActiveBorrow) (p : Place)
    (hmem : { place := p, kind := .mutable } ∈ active) :
    hasConflictingBorrow active p .mutable = true := by
  exact active_exclusive_rejects_conflicting_borrow active
    { place := p, kind := .mutable } p .mutable hmem rfl (conflicts_refl p)

end OwnershipFlow.ExclusiveBorrow
