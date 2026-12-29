import OwnershipFlow.Core

/-! FV-HANDLE-01: Finite-generation slot handles reject stale references after reuse. -/
namespace OwnershipFlow.GenerationHandle

abbrev SlotIndex := Nat
abbrev Generation := Nat

structure SlotHandle where
  index : SlotIndex
  generation : Generation
  deriving DecidableEq, Repr

structure SlotEntry where
  generation : Generation
  maxGeneration : Generation
  occupied : Bool
  deriving DecidableEq, Repr

def handleValid (entry : SlotEntry) (h : SlotHandle) : Bool :=
  entry.occupied && decide (entry.generation = h.generation)

def canReuse (entry : SlotEntry) : Bool :=
  !(entry.occupied) && decide (entry.generation < entry.maxGeneration)

def slotReuse (entry : SlotEntry) : Option SlotEntry :=
  if canReuse entry then
    some { generation := entry.generation + 1
           maxGeneration := entry.maxGeneration
           occupied := true }
  else
    none

def mintHandle (index : SlotIndex) (entry : SlotEntry) : SlotHandle :=
  { index := index, generation := entry.generation }

/-- FV-HANDLE-01: Reuse strictly increments the slot generation. -/
theorem reuse_increments_generation (entry next : SlotEntry)
    (h : slotReuse entry = some next) :
    next.generation = entry.generation + 1 ∧ next.occupied = true := by
  unfold slotReuse at h
  split at h
  · injection h with heq
    rw [← heq]
    exact ⟨rfl, rfl⟩
  · contradiction

/-- FV-HANDLE-01: Reusing a slot invalidates every handle minted with an older generation. -/
theorem reused_slot_rejects_stale_handle (entry next : SlotEntry) (stale : SlotHandle)
    (hreuse : slotReuse entry = some next)
    (hold : stale.generation ≤ entry.generation) :
    handleValid next stale = false := by
  rcases reuse_increments_generation entry next hreuse with ⟨hgen, _⟩
  have hne : next.generation ≠ stale.generation := by omega
  simp [handleValid, hne]

/-- FV-HANDLE-01: The fresh handle minted after reuse validates against the new slot entry. -/
theorem fresh_handle_valid_after_reuse (index : SlotIndex) (entry next : SlotEntry)
    (hreuse : slotReuse entry = some next) :
    handleValid next (mintHandle index next) = true := by
  rcases reuse_increments_generation entry next hreuse with ⟨_, hocc⟩
  simp [handleValid, mintHandle, hocc]

/-- FV-HANDLE-01: Validating a handle implies exact generation equality and occupancy. -/
theorem handle_valid_implies_exact_generation (entry : SlotEntry) (h : SlotHandle)
    (hval : handleValid entry h = true) :
    entry.occupied = true ∧ entry.generation = h.generation := by
  simp only [handleValid, Bool.and_eq_true, decide_eq_true_eq] at hval
  exact hval

/-- FV-HANDLE-01: A slot that reached `maxGeneration` fails closed instead of wrapping around. -/
theorem saturated_slot_refuses_reuse (entry : SlotEntry)
    (hsat : entry.generation = entry.maxGeneration) :
    slotReuse entry = none := by
  have hnotlt : ¬ (entry.generation < entry.maxGeneration) := by omega
  simp [slotReuse, canReuse, hnotlt]

end OwnershipFlow.GenerationHandle
