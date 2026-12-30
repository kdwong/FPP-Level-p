import ClassicalFPP.SectionNineRestrictionRows

/-! Formula for inserting a row of length two on restriction to SO(N).
One box increments the second column. The other lengthens, preserves,
or shortens the first column after complementation. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {N n : ℕ} {μ τ : Fin N → ℕ} {i j : Fin N} {odd : Bool}


theorem restrict_formula (hn : n ≤ N) (hm : Admissible N μ) (k : Fin n) :
    restrictRow hn μ k = (μ (Fin.castLE hn k) - 1) + if k.val < length μ then 1 else 0 := by
  have h₁ := below_column hm.1 1 (Fin.castLE hn k)
  have h₂ := below_column hm.1 2 (Fin.castLE hn k)
  have h₃ := two_le_length hm
  have h₄ : length μ ≤ column μ 1 := min_le_left _ _
  simp only [Fin.val_castLE] at h₁ h₂
  unfold restrictRow
  split_ifs <;> omega

namespace Residual
variable (h : RealBlock N μ i j)
include h

theorem positions : i.val = column μ 2 ∧ j.val = column μ 1 := by
  have h₁ := below_column h.order 2 i
  have h₂ := below_column h.order 1 j
  have hi : i.val ≤ column μ 2 := by
    by_contra! e
    let a : Fin N := ⟨column μ 2,lt_trans e i.isLt⟩
    exact (lt_irrefl _) ((below_column h.order 2 a).mpr (h.before a e))
  have hj : j.val ≤ column μ 1 := by
    by_contra! e
    let a : Fin N := ⟨column μ 1,lt_trans e j.isLt⟩
    exact (lt_irrefl _) ((below_column h.order 1 a).mpr (h.nonzero a e))
  have := h.short
  have := h.empty
  omega

theorem height : i.val ≤ length μ ∧ i.val + 2 ≤ N - column μ 1 := by
  have := h.room
  have := positions h
  have := h.ordered
  unfold length
  omega

theorem tail (a : Fin N) :
    (insertTwo μ i j a - 1) = (μ a - 1) + if a = i then 1 else 0 := by
  have := h.short
  have := h.empty
  have ha : i ≠ j → 0 < μ i := fun he ↦ h.nonzero i (lt_of_le_of_ne h.ordered he)
  unfold insertTwo
  split_ifs <;> subst_vars <;> omega

theorem change (hn : n ≤ N) (a : Fin n) (ha : a.val = i.val) (k : Fin n) :
    row (restrictRow hn (insertTwo μ i j)) k = row (restrictRow hn μ) k +
      axis a k + (if k.val < length (insertTwo μ i j) then 1 else 0) -
      (if k.val < length μ then 1 else 0) := by
  have he : Fin.castLE hn k = i ↔ k = a := by simp [Fin.ext_iff,ha]
  simp only [row,restrict_formula hn h.orthogonal.target,restrict_formula hn h.orthogonal.source,
    tail h,he,Nat.cast_add,axis_apply]
  split_ifs <;> push_cast <;> ring

theorem before_first (hn : n ≤ N) {a : Fin n} (ha : a.val = i.val)
    (k : Fin n) (hka : k < a) : 2 ≤ restrictRow hn μ k := by
  have hk : k.val < i.val := ha ▸ (show k.val < a.val from hka)
  rw [restrictRow,if_pos (hk.trans_le (height h).1)]
  exact h.before _ hk

theorem first (hn : n ≤ N) {a : Fin n} (ha : a.val = i.val) :
    Starts (restrictRow hn μ) a := by
  intro k hk
  apply lt_of_lt_of_le _ (before_first h hn ha k hk)
  have he : Fin.castLE hn a = i := Fin.ext ha
  rw [restrictRow,he]
  split
  · exact h.short
  decide

theorem next_length : length (insertTwo μ i j) = min (column μ 1 + 1) (N - (column μ 1 + 1)) := by
  rw [length,h.columns.1]

end Residual
end TypeBD
end ClassicalFPP.SectionNine
