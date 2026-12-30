import OwnershipFlow.Core

/-! FV-OWN-01: Rooted unique ownership preservation.
    Models unique object ownership records and explicit root tracking across
    acquire, move transfer, and owner drop transitions. -/
namespace OwnershipFlow.RootedUniqueOwnership

abbrev ObjectId := Nat
abbrev OwnerId := Nat

structure Holding where
  obj : ObjectId
  owner : OwnerId
  deriving DecidableEq, Repr

abbrev Holdings := List Holding

structure OwnerState where
  holdings : Holdings
  roots : List ObjectId
  deriving DecidableEq, Repr

def countObj (obj : ObjectId) : Holdings → Nat
  | [] => 0
  | h :: rest => (if h.obj = obj then 1 else 0) + countObj obj rest

def AllUnique (hs : Holdings) : Prop :=
  ∀ obj : ObjectId, countObj obj hs ≤ 1

def AllRooted (s : OwnerState) : Prop :=
  ∀ h : Holding, h ∈ s.holdings → h.obj ∈ s.roots

def RootedUnique (s : OwnerState) : Prop :=
  AllUnique s.holdings ∧ AllRooted s

def acquire (s : OwnerState) (obj : ObjectId) (owner : OwnerId) : OwnerState :=
  if countObj obj s.holdings = 0 then
    { holdings := { obj := obj, owner := owner } :: s.holdings
      roots := obj :: s.roots }
  else
    s

def moveHoldings : Holdings → ObjectId → OwnerId → OwnerId → Holdings
  | [], _, _, _ => []
  | h :: rest, obj, src, dst =>
    if h.obj = obj ∧ h.owner = src then
      { obj := obj, owner := dst } :: moveHoldings rest obj src dst
    else
      h :: moveHoldings rest obj src dst

def moveTransfer (s : OwnerState) (obj : ObjectId) (src dst : OwnerId) : OwnerState :=
  { holdings := moveHoldings s.holdings obj src dst
    roots := s.roots }

def dropHoldings : Holdings → ObjectId → OwnerId → Holdings
  | [], _, _ => []
  | h :: rest, obj, owner =>
    if h.obj = obj ∧ h.owner = owner then
      dropHoldings rest obj owner
    else
      h :: dropHoldings rest obj owner

def dropOwner (s : OwnerState) (obj : ObjectId) (owner : OwnerId) : OwnerState :=
  { holdings := dropHoldings s.holdings obj owner
    roots := s.roots }

inductive OwnerStep where
  | acquire (obj : ObjectId) (owner : OwnerId)
  | move (obj : ObjectId) (src dst : OwnerId)
  | drop (obj : ObjectId) (owner : OwnerId)
  deriving DecidableEq, Repr

def applyStep (s : OwnerState) : OwnerStep → OwnerState
  | .acquire obj owner => acquire s obj owner
  | .move obj src dst => moveTransfer s obj src dst
  | .drop obj owner => dropOwner s obj owner

def applySteps : OwnerState → List OwnerStep → OwnerState
  | s, [] => s
  | s, step :: rest => applySteps (applyStep s step) rest

theorem countObj_moveHoldings (hs : Holdings) (obj query : ObjectId) (src dst : OwnerId) :
    countObj query (moveHoldings hs obj src dst) = countObj query hs := by
  induction hs with
  | nil => rfl
  | cons h rest ih =>
    simp only [moveHoldings]
    split
    · rename_i cond
      rcases cond with ⟨hobj, _⟩
      simp only [countObj, hobj, ih]
    · simp only [countObj, ih]

theorem mem_moveHoldings_obj (hs : Holdings) (obj : ObjectId) (src dst : OwnerId)
    (x : Holding) (hx : x ∈ moveHoldings hs obj src dst) :
    ∃ y : Holding, y ∈ hs ∧ y.obj = x.obj := by
  induction hs with
  | nil => cases hx
  | cons h rest ih =>
    simp only [moveHoldings] at hx
    split at hx
    · rename_i cond
      rcases cond with ⟨hobj, _⟩
      cases hx with
      | head => exact ⟨h, List.mem_cons_self, hobj⟩
      | tail _ hmem =>
        rcases ih hmem with ⟨y, hy, hyeq⟩
        exact ⟨y, List.mem_cons_of_mem h hy, hyeq⟩
    · cases hx with
      | head => exact ⟨h, List.mem_cons_self, rfl⟩
      | tail _ hmem =>
        rcases ih hmem with ⟨y, hy, hyeq⟩
        exact ⟨y, List.mem_cons_of_mem h hy, hyeq⟩

theorem countObj_dropHoldings_le (hs : Holdings) (obj query : ObjectId) (owner : OwnerId) :
    countObj query (dropHoldings hs obj owner) ≤ countObj query hs := by
  induction hs with
  | nil => exact Nat.le_refl 0
  | cons h rest ih =>
    simp only [dropHoldings]
    split
    · simp only [countObj]
      omega
    · simp only [countObj]
      omega

theorem mem_dropHoldings_subset (hs : Holdings) (obj : ObjectId) (owner : OwnerId)
    (x : Holding) (hx : x ∈ dropHoldings hs obj owner) :
    x ∈ hs := by
  induction hs with
  | nil => cases hx
  | cons h rest ih =>
    simp only [dropHoldings] at hx
    split at hx
    · exact List.mem_cons_of_mem h (ih hx)
    · cases hx with
      | head => exact List.mem_cons_self
      | tail _ hmem => exact List.mem_cons_of_mem h (ih hmem)

/-- FV-OWN-01: Acquiring an unowned object preserves unique ownership and rooting. -/
theorem acquire_preserves_rooted_unique (s : OwnerState) (obj : ObjectId) (owner : OwnerId)
    (hinv : RootedUnique s) :
    RootedUnique (acquire s obj owner) := by
  rcases hinv with ⟨huniq, hroot⟩
  by_cases hzero : countObj obj s.holdings = 0
  · simp only [acquire, if_pos hzero]
    constructor
    · intro q
      simp only [countObj]
      by_cases hq : obj = q
      · subst hq
        rw [if_pos rfl, hzero]
        omega
      · rw [if_neg hq]
        have hqle := huniq q
        omega
    · intro x hx
      cases hx with
      | head => exact List.mem_cons_self
      | tail _ hmem => exact List.mem_cons_of_mem obj (hroot x hmem)
  · simp only [acquire, if_neg hzero]
    exact ⟨huniq, hroot⟩

/-- FV-OWN-01: Moving ownership changes the holder without duplicating or unrooting. -/
theorem move_preserves_rooted_unique (s : OwnerState) (obj : ObjectId) (src dst : OwnerId)
    (hinv : RootedUnique s) :
    RootedUnique (moveTransfer s obj src dst) := by
  rcases hinv with ⟨huniq, hroot⟩
  constructor
  · intro q
    simp only [moveTransfer]
    rw [countObj_moveHoldings]
    exact huniq q
  · intro x hx
    simp only [moveTransfer] at hx
    rcases mem_moveHoldings_obj s.holdings obj src dst x hx with ⟨y, hy, hyeq⟩
    simp only [moveTransfer]
    rw [← hyeq]
    exact hroot y hy

/-- FV-OWN-01: Dropping an owner removes its holding without breaking uniqueness or rooting. -/
theorem drop_preserves_rooted_unique (s : OwnerState) (obj : ObjectId) (owner : OwnerId)
    (hinv : RootedUnique s) :
    RootedUnique (dropOwner s obj owner) := by
  rcases hinv with ⟨huniq, hroot⟩
  constructor
  · intro q
    simp only [dropOwner]
    exact Nat.le_trans (countObj_dropHoldings_le s.holdings obj q owner) (huniq q)
  · intro x hx
    simp only [dropOwner] at hx
    simp only [dropOwner]
    exact hroot x (mem_dropHoldings_subset s.holdings obj owner x hx)

/-- FV-OWN-01: Every legal ownership step preserves unique rooted ownership. -/
theorem step_preserves_rooted_unique (s : OwnerState) (step : OwnerStep)
    (hinv : RootedUnique s) :
    RootedUnique (applyStep s step) := by
  cases step with
  | acquire obj owner => exact acquire_preserves_rooted_unique s obj owner hinv
  | move obj src dst => exact move_preserves_rooted_unique s obj src dst hinv
  | drop obj owner => exact drop_preserves_rooted_unique s obj owner hinv

/-- FV-OWN-01: Any finite sequence of steps preserves unique rooted ownership. -/
theorem rooted_owner_preserved_by_steps (s : OwnerState) (steps : List OwnerStep)
    (hinv : RootedUnique s) :
    RootedUnique (applySteps s steps) := by
  induction steps generalizing s with
  | nil => exact hinv
  | cons step rest ih => exact ih (applyStep s step) (step_preserves_rooted_unique s step hinv)

/-- FV-OWN-01: Unique ownership prevents acquiring a second simultaneous holder. -/
theorem unique_owner_excludes_duplicate_holder (s : OwnerState) (obj : ObjectId)
    (owner1 owner2 : OwnerId) (held : countObj obj s.holdings = 1) :
    acquire s obj owner2 = s ∧
    countObj obj (acquire s obj owner2).holdings = 1 := by
  have hne : countObj obj s.holdings ≠ 0 := by omega
  simp only [acquire, if_neg hne]
  exact ⟨rfl, held⟩

end OwnershipFlow.RootedUniqueOwnership
