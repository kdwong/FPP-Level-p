import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneLineBlocks

/-! The two real linear combinations on each hyperbolic pair of axes. -/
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

def combine (f g : ι → ℂ) (k : J → ℂ) (j : J) : ℂ :=
  if h : ∃ p, R.u p = j then f h.choose
  else if h : ∃ p, R.v p = j then g h.choose else k j

omit [Fintype J] [DecidableEq J] in
theorem combine_u (f g : ι → ℂ) (k : J → ℂ) (i : ι) :
    R.combine f g k (R.u i) = f i := by
  have h : ∃ p, R.u p = R.u i := ⟨i,rfl⟩
  rw [combine,dif_pos h,R.u.injective h.choose_spec]

omit [Fintype J] [DecidableEq J] in
theorem combine_v (f g : ι → ℂ) (k : J → ℂ) (i : ι) :
    R.combine f g k (R.v i) = g i := by
  have h : ∃ p, R.v p = R.v i := ⟨i,rfl⟩
  rw [combine,dif_neg (not_exists.mpr fun p ↦ R.disjoint p i),dif_pos h,R.v.injective h.choose_spec]

omit [Fintype J] [DecidableEq J] in
theorem combine_o (f g : ι → ℂ) (k : J → ℂ) {j : J}
    (hu : ∀ i, R.u i ≠ j) (hv : ∀ i, R.v i ≠ j) :
    R.combine f g k j = k j := by
  rw [combine,dif_neg (not_exists.mpr hu),dif_neg (not_exists.mpr hv)]

def isotropicRows : End ℂ (J → ℂ) where
  toFun x := R.combine (fun i ↦ x (R.u i) + x (R.v i))
    (fun i ↦ x (R.u i) - x (R.v i)) x
  map_add' x y := by
    funext j
    simp only [combine,Pi.add_apply]
    split_ifs <;> abel
  map_smul' c x := by
    funext j
    simp only [combine,Pi.smul_apply,RingHom.id_apply]
    split_ifs <;> simp only [smul_add,smul_sub]

def diagonalizer : Matrix J J ℂ := LinearMap.toMatrix' R.isotropicRows

theorem diagonalizer_apply (x : J → ℂ) (j : J) :
    (R.diagonalizer *ᵥ x) j = R.combine (fun i ↦ x (R.u i) + x (R.v i))
      (fun i ↦ x (R.u i) - x (R.v i)) x j := by
  rw [diagonalizer,LinearMap.toMatrix'_mulVec];rfl

theorem isUnit_diagonalizer : IsUnit R.diagonalizer := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  have h₁ (i : ι) := congrFun h (R.u i)
  have h₂ (i : ι) := congrFun h (R.v i)
  simp only [R.diagonalizer_apply,R.combine_u,R.combine_v] at h₁ h₂
  funext j
  by_cases hu : ∃ p, R.u p = j
  · obtain ⟨i,rfl⟩ := hu; linear_combination (h₁ i + h₂ i)/2
  by_cases hv : ∃ p, R.v p = j
  · obtain ⟨i,rfl⟩ := hv; linear_combination (h₁ i - h₂ i)/2
  simpa only [R.diagonalizer_apply,R.combine_o _ _ _ (not_exists.mp hu) (not_exists.mp hv)]
    using congrFun h j

#print axioms isUnit_diagonalizer
end PairedLines
end ClassicalFPP.OrdinaryGrading
