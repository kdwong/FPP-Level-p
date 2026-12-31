import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePairedEnd
import AlgebraicFPP.PlaneAlternatingBasis
import AlgebraicFPP.PlaneEndDensity

/-! The normalization of the relative spin end with any number of other
real planes. The other exponents may coincide. -/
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

open SectionSeven.PlaneEnd
variable {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (R : PairedLines (Fin r × Bool) J) {y : Fin r → ℝ} {i : Fin r}


open OrdinaryInduction
variable {A B g m G : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    [LieRing G] [LieAlgebra ℂ G] {D : Matrix J J ℂ}
    {A₀ : GKCoordinates A g} [hP : A₀.Presentation] {L₀ : GKCoordinates B m} [hM : L₀.Presentation]

theorem diagonal_outer (x : Fin r → ℝ) :
    R.diagonalizer * (∑ k, (x k:ℂ) • R.block k) =
      Matrix.diagonal (fun p ↦ (R.weightsOnRows (outerWeight x) p:ℂ)) * R.diagonalizer := by
  rw [← R.diagonal,Fintype.sum_prod_type]
  simp only [outerWeight,block,Finset.smul_sum]

theorem diagonal_end (i : Fin r) :
    R.diagonalizer * R.block i =
      Matrix.diagonal (fun p ↦ (R.weightsOnRows (endWeight i) p:ℂ)) * R.diagonalizer := by
  rw [← R.diagonal,Fintype.sum_prod_type]
  simp [block,endWeight,ite_smul]

theorem end_density (F₀ : NormalizedData A₀ L₀) (H : F₀.parabolicData.parabolic)
    (hr : LinearMap.range F₀.parabolicData.radicalEmbedding = positiveAdjointSpace H.val)
    (φ : G ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra D) (hs : Dᵀ = D) (hu : D * D = 1)
    (j : g →ₗ⁅ℂ⁆ G) (hi : Function.Injective j) (T : G)
    (hc : ∀ X, (∃ Y, j Y = X) ↔ ⁅T,X⁆ = 0) (hy : ∀ k, y k = 0 ↔ k = i)
    (hT : (φ T).val = ∑ k, (y k:ℂ) • R.block k)
    (hH : (φ (j H.val)).val = R.block i)
    {b : ℕ} (hb : Fintype.card J + 1 = 4*r + 2*b) :
    F₀.halfDensity.differential H = 2*(b:ℂ) := by
  obtain ⟨L,hL⟩ := R.isUnit_diagonalizer
  have h₁ := R.diagonal_outer y
  have h₂ := R.diagonal_end i
  rw [← hL,← hT] at h₁
  rw [← hL,← hH] at h₂
  obtain ⟨C⟩ := Alternating.simultaneous φ hs hu j hi T hc H.val L h₁ h₂
  apply half_density F₀ H hr C (R.endAxes i y hy)
  have ht := R.remaining_card
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at ht
  omega

#print axioms end_density
end PairedLines
end ClassicalFPP.OrdinaryGrading
