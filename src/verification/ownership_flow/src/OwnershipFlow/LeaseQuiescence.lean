import OwnershipFlow.Core

/-! FV-LEASE-01: Eviction cannot race an active reader; expired producer cannot publish. -/
namespace OwnershipFlow.LeaseQuiescence

abbrev Epoch := Nat

structure LeaseState where
  activeReaders : Nat
  currentEpoch : Epoch
  evicted : Bool
  publishedEpoch : Option Epoch
  deriving DecidableEq, Repr

def beginRead (s : LeaseState) : LeaseState :=
  if s.evicted then s else { s with activeReaders := s.activeReaders + 1 }

def endRead (s : LeaseState) : LeaseState :=
  { s with activeReaders := s.activeReaders - 1 }

def canEvict (s : LeaseState) : Bool :=
  !(s.evicted) && (s.activeReaders == 0)

def tryEvict (s : LeaseState) : LeaseState :=
  if canEvict s then { s with evicted := true } else s

def canPublish (s : LeaseState) (producerEpoch : Epoch) : Bool :=
  !(s.evicted) && decide (producerEpoch = s.currentEpoch)

def tryPublish (s : LeaseState) (producerEpoch : Epoch) : LeaseState :=
  if canPublish s producerEpoch then
    { s with publishedEpoch := some producerEpoch }
  else
    s

/-- FV-LEASE-01: Any active reader blocks cache/entry eviction. -/
theorem active_reader_blocks_eviction (s : LeaseState) (hpos : 0 < s.activeReaders) :
    canEvict s = false ∧ tryEvict s = s := by
  have hne : s.activeReaders ≠ 0 := by omega
  simp [canEvict, tryEvict, hne]

/-- FV-LEASE-01: A state transition that flips `evicted` to true proves reader quiescence. -/
theorem eviction_implies_zero_readers (s : LeaseState)
    (hnot : s.evicted = false) (hev : (tryEvict s).evicted = true) :
    s.activeReaders = 0 := by
  unfold tryEvict at hev
  split at hev
  · rename_i hcan
    simp only [canEvict, hnot, Bool.not_false, Bool.true_and, beq_iff_eq] at hcan
    exact hcan
  · rw [hnot] at hev
    contradiction

/-- FV-LEASE-01: An expired producer (older epoch) cannot publish. -/
theorem expired_producer_cannot_publish (s : LeaseState) (producerEpoch : Epoch)
    (hexp : producerEpoch < s.currentEpoch) :
    canPublish s producerEpoch = false ∧ tryPublish s producerEpoch = s := by
  have hne : producerEpoch ≠ s.currentEpoch := by omega
  simp [canPublish, tryPublish, hne]

/-- FV-LEASE-01: An evicted entry cannot accept any publish attempt. -/
theorem evicted_entry_blocks_publish (s : LeaseState) (producerEpoch : Epoch)
    (hev : s.evicted = true) :
    canPublish s producerEpoch = false ∧ tryPublish s producerEpoch = s := by
  simp [canPublish, tryPublish, hev]

/-- FV-LEASE-01: A successful publish implies the producer held the exact current epoch. -/
theorem publish_requires_current_epoch (s : LeaseState) (producerEpoch : Epoch)
    (hprev : s.publishedEpoch ≠ some producerEpoch)
    (hpub : (tryPublish s producerEpoch).publishedEpoch = some producerEpoch) :
    s.evicted = false ∧ producerEpoch = s.currentEpoch := by
  unfold tryPublish at hpub
  split at hpub
  · rename_i hcan
    simp only [canPublish, Bool.and_eq_true, decide_eq_true_eq] at hcan
    cases hev : s.evicted
    · exact ⟨rfl, hcan.2⟩
    · simp [hev] at hcan
  · exact absurd hpub hprev

end OwnershipFlow.LeaseQuiescence
