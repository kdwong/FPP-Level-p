import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagRealRotations

/-! Orthogonality and determinant of an elementary rotation of two rows. -/
noncomputable section
open Module Matrix
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RowRotation

variable {I : Type} [DecidableEq I] [Fintype I]
local notation "M" => Matrix I I ℝ


theorem pair_sum {W : Type} [AddCommMonoid W] {i j : I} (hij : i ≠ j)
    (f g : I → W) (h₁ : f i + f j = g i + g j)
    (h₂ : ∀ k, k ≠ i → k ≠ j → f k = g k) : ∑ k, f k = ∑ k, g k := by
  rw [← Finset.sum_add_sum_compl ({i,j} : Finset I) f,
    ← Finset.sum_add_sum_compl ({i,j} : Finset I) g,Finset.sum_pair hij,
    Finset.sum_pair hij,h₁]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
  simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  exact h₂ k hk.1 hk.2

theorem pair_rotation (X : M) {i j : I} (hij : i ≠ j) (a b : ℝ) (hr : a^2 + b^2 = 1) :
    ∃ Y : M, Rotate X Y i j a b ∧ Yᵀ * Y = Xᵀ * X ∧ Y.det = X.det := by
  let u := a • X i + b • X j
  let v := -b • X i + a • X j
  let Y := (X.updateRow i u).updateRow j v
  have he : Rotate X Y i j a b := by
    refine ⟨fun t ↦ ?_,fun t ↦ ?_,fun k h₁ h₂ t ↦ ?_⟩
    · rw [show Y i = u by simp [Y,updateRow_ne hij]]; rfl
    · rw [show Y j = v by simp [Y]]; rfl
    · rw [show Y k = X k by simp [Y,updateRow_ne h₁,updateRow_ne h₂]]
  refine ⟨Y,he,?_,?_⟩
  · ext p q
    simp only [mul_apply,transpose_apply]
    apply pair_sum hij
    · rw [he.1,he.1,he.2.1,he.2.1]
      linear_combination (X i p * X i q + X j p * X j q) * hr
    intro k h₁ h₂
    simp only [he.2.2 k h₁ h₂]
  · have hs : (X.updateRow j (X i)).updateRow i (X j) = X.submatrix (Equiv.swap i j) id := by
      ext k t
      by_cases h₁ : k = i
      · subst k; simp
      by_cases h₂ : k = j
      · subst k; simp [updateRow_ne h₁]
      simp [updateRow_ne h₁,updateRow_ne h₂,Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    have h₀ : ((X.updateRow j (X i)).updateRow i (X i)).det = 0 := by
      rw [updateRow_comm _ hij.symm,updateRow_eq_self,det_updateRow_eq_zero hij]
    unfold Y v
    rw [det_updateRow_add,det_updateRow_smul,det_updateRow_smul,
      updateRow_comm _ hij,updateRow_comm _ hij,updateRow_eq_self]
    unfold u
    rw [det_updateRow_add,det_updateRow_smul,det_updateRow_smul,h₀,hs,det_permute,
      Equiv.Perm.sign_swap hij,det_updateRow_add,det_updateRow_smul,det_updateRow_smul,
      updateRow_eq_self,det_updateRow_eq_zero hij.symm]
    simp
    linear_combination X.det * hr

#print axioms pair_rotation
end RowRotation
end ClassicalFPP.OrdinaryGrading
