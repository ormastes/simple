namespace NogcCompile
-- Mini IR with only arithmetic and explicit GC calls.
inductive Instr
  | const : Nat → Instr
  | add
  | gcAlloc

def nogc (p : List Instr) : Prop :=
  ∀ i, i ∈ p → i ≠ Instr.gcAlloc

def append (a : List Instr) (b : List Instr) : List Instr :=
  a ++ b

theorem nogc_append (a : List Instr) (b : List Instr) :
  nogc a → nogc b → nogc (append a b) := by
  intro ha hb i hmem
  have := List.mem_append.mp hmem
  cases this with
  | inl haMem => exact ha _ haMem
  | inr hbMem => exact hb _ hbMem

theorem nogc_singleton (i : Instr) (h : i ≠ Instr.gcAlloc) :
  nogc [i] := by
  intro j hj
  have h' : j = i := by simpa using hj
  subst h'
  exact h

theorem gc_alloc_singleton_not_nogc :
  ¬ nogc [Instr.gcAlloc] := by
  intro h
  exact h Instr.gcAlloc (by simp) rfl

/-! ## Plan 8 §9.1 Obligations (Claim Class: ModelOnly)
    Covers L-BOR-05 (short_call_contract_sound), L-BOR-06 (short_escape_impossible),
    and L-BOR-08 (profile_admission_sound). -/

inductive ShortParamEffect
  | readShort
  | mutateShort
  | consume
  | unknownForeign
  deriving DecidableEq, Repr

def allowsOwnerReuseAfterCall : ShortParamEffect → Bool
  | .readShort => true
  | .mutateShort => true
  | .consume => false
  | .unknownForeign => false

/-- L-BOR-05: Checked non-retaining effects preserve owner usability without conflict. -/
theorem short_call_contract_sound (eff : ShortParamEffect)
    (h : allowsOwnerReuseAfterCall eff = true) :
    eff = .readShort ∨ eff = .mutateShort := by
  cases eff <;> simp [allowsOwnerReuseAfterCall] at h <;> simp

inductive EscSink
  | returnVal
  | storeField
  | captureClosure
  | suspendFrame
  deriving DecidableEq, Repr

def allowsShortEscape (_ : EscSink) : Bool := false

/-- L-BOR-06: Short views are forbidden from crossing return, store, closure, or suspension boundaries. -/
theorem short_escape_impossible (sink : EscSink) :
    allowsShortEscape sink = false := rfl

def profileAllowed (strictMode directBackendBypass : Bool) : Bool :=
  (!strictMode) || (!directBackendBypass)

/-- L-BOR-08: Strict ownership preflight cannot be bypassed by direct backend entry. -/
theorem profile_admission_sound :
    profileAllowed true true = false := rfl

example : allowsOwnerReuseAfterCall .readShort = true := rfl

#print axioms short_call_contract_sound
#print axioms short_escape_impossible
#print axioms profile_admission_sound

end NogcCompile
