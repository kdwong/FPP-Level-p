import ClassicalFPP.SectionEightPolarizedCoordinates

/-! The compact diagonal axes of the quaternionic orthogonal real form are imaginary. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {n : ℕ}
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice
local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opp))
local notation "color" => side (n := n)

structure RealMatrixCoordinates (P : CartanPair A g) (n : ℕ) where
  phi : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆
    skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opposite (n := n)))
  theta (X : ℂ ⊗[ℝ] g) :
    (phi (complexificationLieEquiv P.theta X)).val = matrixTheta side (phi X).val
  real (X : ℂ ⊗[ℝ] g) :
    (phi (complexificationConjugation g X)).val =
      -matrixTheta side ((phi X).val.conjTranspose)

namespace RealMatrixCoordinates

variable (M : RealMatrixCoordinates P n)

theorem imaginary (i : J) : σ (M.phi.symm (R i i)) = -M.phi.symm (R i i) := by
  apply M.phi.injective
  change M.phi (σ (M.phi.symm (R i i))) = M.phi (-M.phi.symm (R i i))
  rw [map_neg,M.phi.apply_symm_apply]
  apply Subtype.ext
  change (M.phi (σ (M.phi.symm (R i i)))).val = -(R i i).val
  rw [M.real,M.phi.apply_symm_apply,orthogonalPairingRootVector_eq_diagonal]
  let d : J → ℂ := fun j ↦ (if j = i then 1 else 0) - if j = opposite i then 1 else 0
  have hd : (diagonal d).conjTranspose = diagonal d := by
    ext j k : 1
    by_cases h : j = k
    · subst k
      simp only [Matrix.conjTranspose_apply,Matrix.diagonal_apply_eq,d,star_sub]
      split_ifs <;> simp
    simp [Matrix.diagonal_apply,h,Ne.symm h]
  change -matrixTheta side (diagonal d).conjTranspose = -diagonal d
  rw [hd,PolarizedCoordinates.diagonal_fixed]

def polarized : PolarizedCoordinates P n := ⟨M.phi,M.theta,M.imaginary⟩

end RealMatrixCoordinates

end ClassicalFPP.SectionEight
