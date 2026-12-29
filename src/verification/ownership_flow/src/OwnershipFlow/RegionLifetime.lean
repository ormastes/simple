import OwnershipFlow.Core

/-! FV-REG-01: Region lifetime monotonicity and release safety. -/
namespace OwnershipFlow.RegionLifetime

abbrev RegionId := Nat

/-- Regions are ordered by lexical depth: smaller depth outlives deeper regions. -/
def outlives (outer inner : RegionId) : Prop :=
  outer ≤ inner

structure RegionRef where
  region : RegionId
  active : Bool
  deriving DecidableEq, Repr

structure RegionState where
  liveRegions : List RegionId
  refs : List RegionRef
  deriving DecidableEq, Repr

def hasLiveRefIn (rs : List RegionRef) (reg : RegionId) : Bool :=
  rs.any (fun r => r.active && decide (r.region = reg))

def canRelease (state : RegionState) (reg : RegionId) : Bool :=
  !(hasLiveRefIn state.refs reg)

def releaseRegion (state : RegionState) (reg : RegionId) : RegionState :=
  if canRelease state reg then
    { liveRegions := state.liveRegions.filter (fun id => decide (id ≠ reg))
      refs := state.refs }
  else
    state

def refValid (state : RegionState) (r : RegionRef) : Prop :=
  r.active = true → r.region ∈ state.liveRegions

/-- FV-REG-01: Region outlives relation is reflexive. -/
theorem outlives_refl (r : RegionId) : outlives r r :=
  Nat.le_refl r

/-- FV-REG-01: Region outlives relation is transitive (monotonicity). -/
theorem outlives_trans (a b c : RegionId) (hab : outlives a b) (hbc : outlives b c) :
    outlives a c :=
  Nat.le_trans hab hbc

/-- FV-REG-01: Region outlives relation is antisymmetric. -/
theorem outlives_antisymm (a b : RegionId) (hab : outlives a b) (hba : outlives b a) :
    a = b :=
  Nat.le_antisymm hab hba

/-- FV-REG-01: Any active reference targeting `reg` blocks releasing `reg`. -/
theorem active_ref_blocks_release (state : RegionState) (r : RegionRef)
    (hmem : r ∈ state.refs) (hact : r.active = true) :
    canRelease state r.region = false := by
  have hany : hasLiveRefIn state.refs r.region = true := by
    apply List.any_eq_true.mpr
    exact ⟨r, hmem, by simp [hact]⟩
  simp [canRelease, hany]

/-- FV-REG-01: Releasing a region preserves every surviving valid active reference. -/
theorem release_preserves_surviving_refs (state : RegionState) (reg : RegionId)
    (r : RegionRef) (hmem : r ∈ state.refs) (hvalid : refValid state r) :
    refValid (releaseRegion state reg) r := by
  unfold releaseRegion
  split
  · rename_i hcan
    intro hact
    have hne : r.region ≠ reg := by
      intro heq
      have hblocked : canRelease state r.region = false :=
        active_ref_blocks_release state r hmem hact
      rw [heq] at hblocked
      simp [hcan] at hblocked
    have hin : r.region ∈ state.liveRegions := hvalid hact
    exact List.mem_filter.mpr ⟨hin, decide_eq_true hne⟩
  · exact hvalid

/-- FV-REG-01: Releasing a strictly deeper child region never invalidates a parent region. -/
theorem child_release_preserves_parent (state : RegionState) (parent child : RegionId)
    (hstrict : parent < child) (hin : parent ∈ state.liveRegions) :
    parent ∈ (releaseRegion state child).liveRegions := by
  have hne : parent ≠ child := by omega
  unfold releaseRegion
  split
  · exact List.mem_filter.mpr ⟨hin, decide_eq_true hne⟩
  · exact hin

end OwnershipFlow.RegionLifetime
