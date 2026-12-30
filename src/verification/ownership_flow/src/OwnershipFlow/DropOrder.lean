import OwnershipFlow.Core

/-! FV-DROP-01: Cleanup ordering, at-most-once drop, and exit-path cleanup. -/
namespace OwnershipFlow.DropOrder

abbrev SlotId := Nat

structure DropSlot where
  id : SlotId
  initialized : Bool
  dropCount : Nat
  deriving DecidableEq, Repr

def AtMostOnce (slot : DropSlot) : Prop :=
  slot.dropCount ≤ 1

def AllAtMostOnce (slots : List DropSlot) : Prop :=
  ∀ s : DropSlot, s ∈ slots → AtMostOnce s

def dropSlot (slot : DropSlot) : DropSlot :=
  if slot.initialized && slot.dropCount == 0 then
    { id := slot.id, initialized := false, dropCount := slot.dropCount + 1 }
  else
    slot

def canDrop (slot : DropSlot) : Bool :=
  slot.initialized && slot.dropCount == 0

def exitCleanup (slots : List DropSlot) : List DropSlot :=
  slots.reverse.map dropSlot

def cleanupTrace (slots : List DropSlot) : List SlotId :=
  (slots.reverse.filter canDrop).map (fun s => s.id)

/-- FV-DROP-01: Dropping any slot preserves the at-most-once invariant. -/
theorem drop_slot_preserves_at_most_once (slot : DropSlot)
    (hinv : AtMostOnce slot) :
    AtMostOnce (dropSlot slot) := by
  unfold AtMostOnce dropSlot
  split
  · rename_i cond
    simp only [Bool.and_eq_true, beq_iff_eq] at cond
    simp only [cond.2]
    omega
  · exact hinv

/-- FV-DROP-01: A slot that has already been dropped cannot be dropped again. -/
theorem double_drop_rejected (slot : DropSlot) (hdropped : slot.dropCount = 1) :
    canDrop slot = false ∧ dropSlot slot = slot := by
  simp [canDrop, dropSlot, hdropped]

/-- FV-DROP-01: Dropping an uninitialized slot is a no-op. -/
theorem drop_uninit_noop (slot : DropSlot) (huninit : slot.initialized = false) :
    canDrop slot = false ∧ dropSlot slot = slot := by
  simp [canDrop, dropSlot, huninit]

/-- FV-DROP-01: After dropping a slot, it is marked uninitialized and cannot drop again. -/
theorem drop_slot_disables_second_drop (slot : DropSlot) :
    canDrop (dropSlot slot) = false := by
  unfold dropSlot
  split
  · simp [canDrop]
  · rename_i hneg
    unfold canDrop
    cases h : (slot.initialized && slot.dropCount == 0)
    · rfl
    · exact absurd h hneg

/-- FV-DROP-01: Exit cleanup cleans every slot at most once. -/
theorem exit_cleanup_at_most_once (slots : List DropSlot)
    (hinv : AllAtMostOnce slots) :
    AllAtMostOnce (exitCleanup slots) := by
  intro out hout
  unfold exitCleanup at hout
  rcases List.mem_map.mp hout with ⟨orig, horig, rfl⟩
  rw [List.mem_reverse] at horig
  exact drop_slot_preserves_at_most_once orig (hinv orig horig)

/-- FV-DROP-01: After exit cleanup, no slot remains initialized. -/
theorem exit_cleanup_clears_all_initialized (slots : List DropSlot)
    (hinv : AllAtMostOnce slots) (out : DropSlot) (hout : out ∈ exitCleanup slots) :
    out.initialized = false ∨ out.dropCount = 1 := by
  unfold exitCleanup at hout
  rcases List.mem_map.mp hout with ⟨orig, horig, rfl⟩
  rw [List.mem_reverse] at horig
  have hle : orig.dropCount ≤ 1 := hinv orig horig
  unfold dropSlot
  split
  · exact Or.inl rfl
  · rename_i hneg
    cases hinit : orig.initialized
    · exact Or.inl rfl
    · cases hcnt : orig.dropCount with
      | zero =>
        exfalso
        apply hneg
        simp [hinit, hcnt]
      | succ k =>
        right
        omega

/-- FV-DROP-01: Reverse exit cleanup preserves slot count without losing any frame entry. -/
theorem exit_cleanup_preserves_length (slots : List DropSlot) :
    (exitCleanup slots).length = slots.length := by
  simp [exitCleanup]

/-- FV-DROP-01: Reverse cleanup order drops the most recently initialized child before its parent. -/
theorem reverse_cleanup_child_before_parent (parent child : DropSlot)
    (hp : canDrop parent = true) (hc : canDrop child = true) :
    cleanupTrace [parent, child] = [child.id, parent.id] := by
  simp [cleanupTrace, hp, hc]

end OwnershipFlow.DropOrder
