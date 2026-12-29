import OwnershipFlow.Core

/-! FV-OWN-02: Moved / uninitialized / dropped place-state lattice refinement
    and OwnershipBlockState indexed view refinement against `OwnershipFlow.Core`. -/
namespace OwnershipFlow.PlaceStateRefinement

open OwnershipFlow

/-- Four-point initialization/hazard lattice for a storage place.
    `live` is the unique state permitting a read or move; all other states
    represent hazards that must be rejected on use. -/
inductive InitState where
  | live
  | uninit
  | moved
  | dropped
  deriving DecidableEq, Repr

/-- Lattice join on control-flow merges. Any hazard dominates `live`;
    distinct hazards conservatively collapse to `moved` (unusable). -/
def joinInit : InitState → InitState → InitState
  | .live, s => s
  | s, .live => s
  | .uninit, .uninit => .uninit
  | .moved, .moved => .moved
  | .dropped, .dropped => .dropped
  | _, _ => .moved

def canUse : InitState → Bool
  | .live => true
  | .uninit => false
  | .moved => false
  | .dropped => false

def isHazard (s : InitState) : Bool := !(canUse s)

inductive StateOp where
  | init
  | use
  | move
  | drop
  deriving DecidableEq, Repr

def stepInit (s : InitState) : StateOp → InitState
  | .init => .live
  | .use => s
  | .move => .moved
  | .drop => .dropped

def rejectsInit (s : InitState) : StateOp → Bool
  | .init => false
  | .use => isHazard s
  | .move => isHazard s
  | .drop => isHazard s

/-- FV-OWN-02: Use is permitted strictly when the place state is `live`. -/
theorem use_requires_live (s : InitState) :
    rejectsInit s .use = false ↔ s = .live := by
  cases s <;> simp [rejectsInit, isHazard, canUse]

/-- FV-OWN-02: Reading or moving an uninitialized place is rejected. -/
theorem uninit_use_and_move_rejected :
    rejectsInit .uninit .use = true ∧ rejectsInit .uninit .move = true := by
  decide

/-- FV-OWN-02: Reading or moving a moved place is rejected. -/
theorem moved_use_and_move_rejected :
    rejectsInit .moved .use = true ∧ rejectsInit .moved .move = true := by
  decide

/-- FV-OWN-02: Reading or moving a dropped place is rejected. -/
theorem dropped_use_and_move_rejected :
    rejectsInit .dropped .use = true ∧ rejectsInit .dropped .move = true := by
  decide

/-- FV-OWN-02: Dropping a place prevents any subsequent use. -/
theorem drop_prevents_subsequent_use (s : InitState) :
    rejectsInit (stepInit s .drop) .use = true := by
  simp [stepInit, rejectsInit, isHazard, canUse]

/-- FV-OWN-02: Reinitializing any hazard restores a usable `live` state. -/
theorem init_restores_live (s : InitState) :
    rejectsInit (stepInit s .init) .use = false := by
  simp [stepInit, rejectsInit, isHazard, canUse]

/-- FV-OWN-02: Join lattice is idempotent. -/
theorem join_init_idem (s : InitState) :
    joinInit s s = s := by
  cases s <;> rfl

/-- FV-OWN-02: Join lattice is commutative. -/
theorem join_init_comm (a b : InitState) :
    joinInit a b = joinInit b a := by
  cases a <;> cases b <;> rfl

/-- FV-OWN-02: Join lattice is associative. -/
theorem join_init_assoc (a b c : InitState) :
    joinInit (joinInit a b) c = joinInit a (joinInit b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- FV-OWN-02: Any hazard on the left predecessor propagates through a join. -/
theorem join_init_preserves_left_hazard (a b : InitState)
    (h : isHazard a = true) :
    isHazard (joinInit a b) = true := by
  cases a <;> cases b <;> simp_all [joinInit, isHazard, canUse]

/-- FV-OWN-02: Any hazard on the right predecessor propagates through a join. -/
theorem join_init_preserves_right_hazard (a b : InitState)
    (h : isHazard b = true) :
    isHazard (joinInit a b) = true := by
  rw [join_init_comm]
  exact join_init_preserves_left_hazard b a h

/-- Abstract specification of `OwnershipBlockState` local/other partitioning
    from `src/compiler/55.borrow/borrow_check/ownership_flow.spl`. -/
def isLocalRoot (p : Place) : Bool :=
  match p.base, p.projections with
  | .local _, [] => true
  | _, _ => false

def localIdOf (p : Place) : Option Id :=
  match p.base with
  | .local id => some id
  | _ => none

def bucketMatch (query moved : Place) : Bool :=
  decide (query.base = moved.base)

/-- FV-OWN-02: Base-indexed conflict lookup refines linear `rejects (.read _)`. -/
theorem indexed_read_conflict_refines (state : List Place) (p : Place) :
    (state.filter (fun m => bucketMatch p m)).any (fun m => conflicts p m) =
    rejects state (.read p) := by
  induction state with
  | nil => rfl
  | cons m rest ih =>
    rw [List.filter_cons]
    by_cases hbase : p.base = m.base
    · simp [bucketMatch, hbase, rejects, ih]
    · simp [bucketMatch, hbase, rejects, ih, different_base_no_conflict]

/-- FV-OWN-02: Base-indexed write-conflict lookup refines linear `rejects (.write _)`. -/
theorem indexed_write_conflict_refines (state : List Place) (p : Place) :
    (state.filter (fun m => bucketMatch p m)).any
      (fun m => decide (m.projections.length < p.projections.length) && conflicts p m) =
    rejects state (.write p) := by
  induction state with
  | nil => rfl
  | cons m rest ih =>
    rw [List.filter_cons]
    by_cases hbase : p.base = m.base
    · simp [bucketMatch, hbase, rejects, ih]
    · simp [bucketMatch, hbase, rejects, ih, different_base_no_conflict]

/-- FV-OWN-02: Fast-path empty local bucket is sound for Revive. -/
theorem empty_bucket_revive_sound (state : List Place) (write : Place)
    (hnone : ∀ m, m ∈ state → write.base ≠ m.base) :
    transfer state (.revive write) = state := by
  induction state with
  | nil => rfl
  | cons m rest ih =>
    have hne : write.base ≠ m.base := hnone m List.mem_cons_self
    have hcov : covers write m = false := by simp [covers, hne]
    have hrest : ∀ x, x ∈ rest → write.base ≠ x.base :=
      fun x hx => hnone x (List.mem_cons_of_mem m hx)
    simp only [transfer, List.filter_cons, hcov, Bool.not_false]
    simp [ih hrest]

/-- FV-OWN-02: Exact-local fast check agrees with `conflicts` when `place` has empty projections. -/
theorem exact_local_conflicts_iff_same_base (id : Id) (moved : Place) :
    conflicts ⟨.local id, []⟩ moved = decide (moved.base = .local id) := by
  simp only [conflicts, pathOverlap]
  by_cases h : Base.local id = moved.base
  · simp [h]
  · have h' : moved.base ≠ Base.local id := fun heq => h heq.symm
    simp [h, h']

end OwnershipFlow.PlaceStateRefinement
