/-
  UiCompositor.SimpleOsWmProofs — Lean 4 proof obligations for SimpleOS WM
  damage coverage, viewport clipping, padded scanline stride bounds, and
  monotonic sequence ordering under adjacent motion coalescing.

  All proof obligations completely discharged in core Lean 4.
-/

import UiCompositor.Basic
import UiCompositor.Theorems

namespace UiCompositor

/-- Clipping an arbitrary rect against viewport `vp` yields a well-formed rect
    contained wholly inside `vp`. -/
theorem clip_contained_in_viewport (r vp c : Rect2)
    (h : Rect2.clip r vp = some c) :
    RectContains vp c ∧ c.wf := by
  refine ⟨clip_inside_right r vp c h, ?_⟩
  simp only [Rect2.clip] at h
  by_cases hcond : min r.right vp.right > max r.x vp.x ∧ min r.bottom vp.bottom > max r.y vp.y
  · rw [if_pos hcond] at h
    have heq := Option.some.inj h
    subst heq
    simp only [Rect2.wf]
    omega
  · rw [if_neg hcond] at h
    exact absurd h (by simp)

/-- Bounding-box merge of old damage and new damage covers both rectangles. -/
theorem merge_covers_old_and_new (old_r new_r : Rect2) :
    RectContains (Rect2.merge old_r new_r) old_r ∧
    RectContains (Rect2.merge old_r new_r) new_r := by
  exact ⟨merge_covers_left old_r new_r, merge_covers_right old_r new_r⟩

/-- Padded scanline stride arithmetic helper: pixel `(x, y)` fits inside
    `h * pitch` bytes when `w * 4 <= pitch`. -/
def stridePixelEndByte (x y pitch : Int) : Int :=
  y * pitch + x * 4 + 4

theorem stride_pixel_offset_in_bounds (x y w h pitch : Int)
    (hx0 : 0 ≤ x) (hxw : x + 1 ≤ w)
    (hy0 : 0 ≤ y) (hyh : y + 1 ≤ h)
    (hpitch : w * 4 ≤ pitch) :
    stridePixelEndByte x y pitch ≤ h * pitch := by
  unfold stridePixelEndByte
  have hx4 : x * 4 + 4 ≤ pitch := by omega
  have hpitch_nn : 0 ≤ pitch := by omega
  have hmul : (y + 1) * pitch ≤ h * pitch :=
    Int.mul_le_mul_of_nonneg_right hyh hpitch_nn
  have hexpand : y * pitch + pitch = (y + 1) * pitch := by
    rw [Int.add_mul, Int.one_mul]
  omega

/-- Strictly increasing sequence predicate over delivered seat event sequences. -/
inductive StrictlyIncreasing : List Int → Prop where
  | nil : StrictlyIncreasing []
  | single (a : Int) : StrictlyIncreasing [a]
  | cons {a b : Int} {rest : List Int} :
      a < b → StrictlyIncreasing (b :: rest) → StrictlyIncreasing (a :: b :: rest)

/-- Head-preserving motion coalescing drops the intermediate motion event `b`
    when adjacent to compatible motion `a`, keeping strict monotonicity. -/
theorem coalesced_seq_strictly_increasing (a b : Int) (rest : List Int)
    (h : StrictlyIncreasing (a :: b :: rest)) :
    StrictlyIncreasing (a :: rest) := by
  cases rest with
  | nil => exact StrictlyIncreasing.single a
  | cons c cs =>
      cases h with
      | cons hab hbc =>
          cases hbc with
          | cons hbc_lt hrest =>
              exact StrictlyIncreasing.cons (Int.lt_trans hab hbc_lt) hrest

end UiCompositor
