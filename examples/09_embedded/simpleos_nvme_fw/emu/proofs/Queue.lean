/-
  Queue.lean — invariants for the device SQ/CQ in nvme_device.spl.

  CORRESPONDENCE: the emulator's submission/completion queues are append-only
  columns of length `count` (sq_*/cq_* grow via .push) read by a MONOTONIC head
  cursor (sq_head / cq_head) — NOT a modular ring. Reap is guarded exactly as in
  nvme_device.spl:
      if nvme_cq_drained(cq_head, cq_cid.length()) then (empty)
      else read at cq_head; cq_head += 1
  The scalar lemmas cover a single count. The CQ model below tracks all three
  lengths at method boundaries, assuming successful pushes with representable lengths.
  The signed cursor lemma checks that incrementing a head below its count cannot overflow.
  This is a handwritten model using Lean core and omega.
-/
set_option linter.unusedVariables false

theorem cq_signed_head_increment (head count : BitVec 64) (ready : head.toInt < count.toInt) :
    (head + 1#64).toInt = head.toInt + 1 ∧ head.toInt + 1 ≤ count.toInt := by
  have next_le : head.toInt + 1 ≤ count.toInt := by omega
  have lower := BitVec.le_toInt head
  have upper := BitVec.toInt_lt (x := count)
  refine ⟨?_, next_le⟩
  calc
    (head + 1#64).toInt = (BitVec.ofInt 64 (head.toInt + 1)).toInt := by
      rw [BitVec.ofInt_add]
      simp
    _ = head.toInt + 1 := BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

-- A fresh head (0) is within [0, count] for any non-negative count.
theorem head_init_in_range (count : Int) (h : 0 ≤ count) :
    0 ≤ (0 : Int) ∧ (0 : Int) ≤ count := by omega

-- Guarded reap: when the guard `head < count` holds (head ≥ 0), the access index
-- `head` is a valid in-bounds index into the length-`count` columns.
theorem guarded_reap_in_bounds (head count : Int)
    (hh : 0 ≤ head) (hlt : head < count) :
    0 ≤ head ∧ head < count := by omega

-- Advancing the head past a valid slot keeps it within [0, count] (never past end).
theorem advance_keeps_le (head count : Int)
    (hh : 0 ≤ head) (hlt : head < count) :
    0 ≤ head + 1 ∧ head + 1 ≤ count := by omega

-- The reap guard is total: either the queue is drained (head ≥ count, no access)
-- or the access index is in bounds. No execution path reads out of range.
theorem reap_guard_total (head count : Int) (hh : 0 ≤ head) :
    head ≥ count ∨ (0 ≤ head ∧ head < count) := by omega

structure CQ where
  head : Int
  cidLen : Int
  statusLen : Int
  infoLen : Int

def CQ.Valid (q : CQ) : Prop :=
  0 ≤ q.head ∧ q.head ≤ q.cidLen ∧ q.cidLen = q.statusLen ∧ q.cidLen = q.infoLen

-- nvme_emu_new initializes three empty columns and a zero head.
def CQ.empty : CQ := ⟨0, 0, 0, 0⟩

theorem CQ.empty_valid : CQ.empty.Valid := by
  simp [CQ.Valid, CQ.empty]

-- post pushes once per column before returning.
def CQ.post (q : CQ) : CQ :=
  ⟨q.head, q.cidLen + 1, q.statusLen + 1, q.infoLen + 1⟩

theorem CQ.post_valid (q : CQ) (h : q.Valid) : q.post.Valid := by
  simp only [CQ.Valid, CQ.post] at *
  omega

-- host_reap returns unchanged when drained. Otherwise it reads
-- all three columns at the old head, then increments it.
def CQ.drained (q : CQ) : Prop := q.head ≥ q.cidLen
def CQ.advance (q : CQ) : CQ := { q with head := q.head + 1 }

theorem CQ.reap_safe (q : CQ) (h : q.Valid) (ready : ¬ q.drained) :
    0 ≤ q.head ∧ q.head < q.cidLen ∧ q.head < q.statusLen ∧
    q.head < q.infoLen ∧ q.advance.Valid := by
  simp only [CQ.Valid, CQ.drained, CQ.advance] at *
  omega
