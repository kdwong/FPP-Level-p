import AlgebraicFPP.OrientedBottom

/-! A weakly increasing odd function of the contents defines
a larger parabolic. In particular a connected interval of positive
contents can be retained as one unitary factor. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 530000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionSix
open SectionSeven


section
variable {H I E : Type} [AddCommGroup H] [Module ℂ H]
  (e : Basis I ℂ (Dual ℂ H)) {U V : H}
  {f : ℝ → ℝ}

theorem coarsen_root_sign (hm : Monotone f) (ho : ∀ x, f (-x) = -f x)
    (h : ∀ i, (e i V).re = f (e i U).re)
    {α : Dual ℂ H} (hα : α ∈ compactRowCoordinateRoots E e)
    (hp : 0 ≤ (α U).re) : 0 ≤ (α V).re := by
  have hz : f 0 = 0 := by have ht := ho 0; rw [neg_zero] at ht; linarith
  rcases hα.2 with ⟨_,i,rfl|rfl⟩ | ⟨i,j,_,rfl|rfl|rfl⟩ <;>
    simp only [LinearMap.neg_apply,LinearMap.add_apply,LinearMap.sub_apply,
      Complex.neg_re,Complex.add_re,Complex.sub_re,h] at hp ⊢
  · exact hz.ge.trans (hm hp)
  · exact neg_nonneg.mpr ((hm (neg_nonneg.mp hp)).trans hz.le)
  · exact sub_nonneg.mpr (hm (sub_nonneg.mp hp))
  · have h' := hm (show -(e i U).re ≤ (e j U).re by linarith)
    rw [ho] at h'
    linarith
  have h' := hm (show (e i U).re ≤ -(e j U).re by linarith)
  rw [ho] at h'
  linarith

end

/-- The coarsening for the unitary interval [l,h]. Values below
the interval have grade zero, the interval has grade one, and
larger contents have grade two. -/
def intervalGrade (l h x : ℝ) : ℝ :=
  (if l ≤ x then 1 else 0) + (if h < x then 1 else 0) -
    ((if l ≤ -x then 1 else 0) + (if h < -x then 1 else 0))

theorem intervalGrade_monotone (l h : ℝ) : Monotone (intervalGrade l h) := by
  intro x y hxy
  unfold intervalGrade
  apply sub_le_sub
  · apply add_le_add
    · split_ifs <;> norm_num <;> linarith
    split_ifs <;> norm_num <;> linarith
  apply add_le_add
  · split_ifs <;> norm_num <;> linarith
  split_ifs <;> norm_num <;> linarith

theorem intervalGrade_odd (l h x : ℝ) : intervalGrade l h (-x) = -intervalGrade l h x := by
  simp only [intervalGrade,neg_neg,neg_sub]

theorem intervalGrade_nonneg {l h x : ℝ} (hl : 0 < l) (hle : l ≤ h) (hx : 0 ≤ x) :
    intervalGrade l h x = (if l ≤ x then 1 else 0) + (if h < x then 1 else 0) := by
  rw [intervalGrade, if_neg (show ¬ l ≤ -x by linarith), if_neg (show ¬ h < -x by linarith),
    add_zero, sub_zero]

end ClassicalFPP.SectionSix
