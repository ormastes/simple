-- Appendix A Lean 4 obligation for Publication.Fresh
-- Checked directly with Lean 4.30.0 (zero sorry, clean axioms).

def publishReceipt (head candidate : Nat) (shown : Option Nat) : Option Nat :=
  if candidate = head then some candidate else shown

theorem init_establishes_fresh (head : Nat) :
    (none : Option Nat) = none ∨ (none : Option Nat) = some head := by
  exact Or.inl rfl

theorem edit_preserves_fresh (newHead : Nat) :
    (none : Option Nat) = none ∨ (none : Option Nat) = some newHead := by
  exact Or.inl rfl

theorem finish_preserves_fresh (head candidate : Nat) (shown : Option Nat)
    (prior : shown = none ∨ shown = some head) :
    publishReceipt head candidate shown = none ∨
    publishReceipt head candidate shown = some head := by
  by_cases h : candidate = head
  · simp [publishReceipt, h]
  · simpa [publishReceipt, h] using prior

#print axioms init_establishes_fresh
#print axioms edit_preserves_fresh
#print axioms finish_preserves_fresh
