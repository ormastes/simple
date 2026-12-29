import OwnershipFlow.Core

/-! FV-FAIL-01: Failure leaves no published partial success and no unowned reservation. -/
namespace OwnershipFlow.FailureReservation

structure TxState where
  reserved : Nat
  owned : Nat
  staged : Nat
  published : Nat
  failed : Bool
  deriving DecidableEq, Repr

def Balanced (s : TxState) : Prop :=
  s.reserved = s.owned

def Safe (s : TxState) : Prop :=
  Balanced s ∧ (s.failed = true → s.published = 0)

def reserve (s : TxState) (n : Nat) : TxState :=
  { s with reserved := s.reserved + n, owned := s.owned + n }

def stage (s : TxState) (n : Nat) : TxState :=
  if s.failed then s else { s with staged := s.staged + n }

def failTx (s : TxState) : TxState :=
  { reserved := 0, owned := 0, staged := 0, published := 0, failed := true }

def commitTx (s : TxState) : TxState :=
  if s.failed then
    { reserved := 0, owned := 0, staged := 0, published := 0, failed := true }
  else
    { reserved := 0, owned := 0, staged := 0, published := s.published + s.staged, failed := false }

def abortTx (s : TxState) : TxState :=
  { reserved := 0, owned := 0, staged := 0, published := 0, failed := s.failed }

/-- FV-FAIL-01: Aborting leaves zero published partial results and zero unowned reservations. -/
theorem abort_leaves_clean_state (s : TxState) :
    (abortTx s).published = 0 ∧
    (abortTx s).reserved = 0 ∧
    (abortTx s).owned = 0 ∧
    Safe (abortTx s) := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- FV-FAIL-01: Failing a transaction leaves zero published partial output and zero reservations. -/
theorem fail_leaves_no_partial_or_leak (s : TxState) :
    (failTx s).published = 0 ∧
    (failTx s).reserved = 0 ∧
    (failTx s).owned = 0 ∧
    (failTx s).staged = 0 ∧
    Safe (failTx s) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- FV-FAIL-01: A failed transaction cannot publish staged output when committed. -/
theorem failed_commit_cannot_publish_partial (s : TxState) (hfail : s.failed = true) :
    (commitTx s).published = 0 ∧
    (commitTx s).reserved = 0 ∧
    (commitTx s).owned = 0 := by
  simp [commitTx, hfail]

/-- FV-FAIL-01: Reserving resources preserves exact reservation-ownership balance and safety. -/
theorem reserve_preserves_safe (s : TxState) (n : Nat) (hsafe : Safe s) :
    Safe (reserve s n) := by
  rcases hsafe with ⟨hbal, hpub⟩
  constructor
  · simp only [Balanced, reserve]
    omega
  · intro hf
    exact hpub hf

/-- FV-FAIL-01: Committing preserves the safety invariant in both success and failure states. -/
theorem commit_preserves_safe (s : TxState) :
    Safe (commitTx s) := by
  unfold commitTx Safe Balanced
  split
  · exact ⟨rfl, fun _ => rfl⟩
  · rename_i hneg
    exact ⟨rfl, fun hf => absurd hf hneg⟩

/-- FV-FAIL-01: Staging preserves reservation balance and failure safety. -/
theorem stage_preserves_safe (s : TxState) (n : Nat) (hsafe : Safe s) :
    Safe (stage s n) := by
  unfold stage
  split
  · exact hsafe
  · exact hsafe

end OwnershipFlow.FailureReservation
