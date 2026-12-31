import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneIsotropicRows

/-! The eigenvalues in the fixed isotropic basis are linear in all the split coordinates. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PairedLines
variable {ι J : Type} [Fintype J] [DecidableEq J] (R : PairedLines ι J)


theorem single_axis (i : ι) (j k : J) :
    (R.diagonalizer * R.axis i) j k =
    R.combine (fun a ↦ if a = i then 1 else 0)
      (fun a ↦ if a = i then -1 else 0) (fun _ ↦ 0) j * R.diagonalizer j k := by
  let x : J → ℂ := Pi.single k (1:ℂ)
  have h (X : Matrix J J ℂ) : X j k = (X *ᵥ x) j := by
    unfold x; rw [Matrix.mulVec_single_one]; rfl
  rw [h (R.diagonalizer * R.axis i),h R.diagonalizer,←Matrix.mulVec_mulVec,R.diagonalizer_apply,R.diagonalizer_apply]
  have hv (a : J) : (R.axis i *ᵥ x) a =
      (if a = R.u i then x (R.v i) else 0) + if a = R.v i then x (R.u i) else 0 := by
    simp [axis,symmetricUnit,Matrix.add_mulVec,Matrix.single_mulVec,Function.update_apply]
  by_cases h₁ : ∃ p, R.u p = j
  · obtain ⟨p,rfl⟩ := h₁
    rw [R.combine_u,R.combine_u,R.combine_u,hv,hv]
    by_cases hp : p = i <;> simp [hp,R.disjoint,Ne.symm (R.disjoint i p),Ne.symm (R.disjoint i i)]
    <;> ring
  by_cases h₂ : ∃ p, R.v p = j
  · obtain ⟨p,rfl⟩ := h₂
    rw [R.combine_v,R.combine_v,R.combine_v,hv,hv]
    by_cases hp : p = i <;> simp [hp,R.disjoint,Ne.symm (R.disjoint i p),Ne.symm (R.disjoint i i)]
    <;> ring
  simp only [R.combine_o _ _ _ (not_exists.mp h₁) (not_exists.mp h₂),hv,
    if_neg (Ne.symm (not_exists.mp h₁ i)),if_neg (Ne.symm (not_exists.mp h₂ i)),
    zero_add,zero_mul]

def weightsOnRows (d : ι → ℝ) : J → ℝ :=
  fun j ↦ (R.combine (fun i ↦ (d i:ℂ)) (fun i ↦ -(d i:ℂ)) (fun _ ↦ 0) j).re

theorem diagonal [Fintype ι] (d : ι → ℝ) :
    R.diagonalizer * (∑ i, (d i:ℂ) • R.axis i) =
      Matrix.diagonal (fun i ↦ (R.weightsOnRows d i:ℂ)) * R.diagonalizer := by
  ext j k
  rw [Finset.mul_sum,Matrix.sum_apply,Matrix.diagonal_mul]
  simp only [Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,R.single_axis,weightsOnRows]
  by_cases h₁ : ∃ p, R.u p = j
  · obtain ⟨p,rfl⟩ := h₁
    simp [R.combine_u,ite_mul]
  by_cases h₂ : ∃ p, R.v p = j
  · obtain ⟨p,rfl⟩ := h₂
    simp [R.combine_v,ite_mul]
  simp [R.combine_o _ _ _ (not_exists.mp h₁) (not_exists.mp h₂)]

#print axioms diagonal
end PairedLines
end ClassicalFPP.OrdinaryGrading
