-- Deliberate unguarded / admitted mutant for V1/V5 negative verification.

def publishReceiptUnguarded (_head candidate : Nat) (_shown : Option Nat) : Option Nat :=
  some candidate

theorem finish_preserves_fresh (head candidate : Nat) (shown : Option Nat)
    (_prior : shown = none ∨ shown = some head) :
    publishReceiptUnguarded head candidate shown = none ∨
    publishReceiptUnguarded head candidate shown = some head := by
  sorry

#print axioms finish_preserves_fresh
