import AlgebraicFPP.Symplectic.SiegelMatrixAction
import AlgebraicFPP.Symplectic.SiegelMatrixReal
import AlgebraicFPP.Symplectic.SiegelCompactPoint

/-! The matrix realization of the unitary factor of the quaternionic Siegel Levi. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (p q : ℕ)
private local instance siegelMatrixCoordinatesOrder : LinearOrder (Fin p ⊕ Fin q) :=
  inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))

private theorem unitary_blocks_conjugate
    (a a' : Matrix (Fin p) (Fin p) ℂ) (b b' : Matrix (Fin q) (Fin q) ℂ)
    (h : unitaryBlockDiagonal a b = (unitaryBlockDiagonal a' b').conjTranspose) :
    a = a'.conjTranspose ∧ b = b'.conjTranspose := by
  constructor
  · ext i j
    have he := congrFun (congrFun h (finSumFinEquiv (.inl i))) (finSumFinEquiv (.inl j))
    simpa only [unitaryBlockDiagonal, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁] using he
  · ext i j
    have he := congrFun (congrFun h (finSumFinEquiv (.inr i))) (finSumFinEquiv (.inr j))
    simpa only [unitaryBlockDiagonal, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂] using he

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀
local notation "S" => ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra p q
local notation "V" => compactUnitaryFactorUniversal p q
local notation "C₁" => compactUnitaryFactorCoordinates p q
local notation "γu" => quaternionicSiegelUnitaryConjugation p q α β hα hβ i₀

theorem siegelMatrix_compactConjugation (k : WithConv ((S) →ₐ[ℂ] ℂ)) :
    (((C₁).points ((γu).coordinate.point k)).1).val = ((((C₁).points k).1)⁻¹).val.conjTranspose ∧
    (((C₁).points ((γu).coordinate.point k)).2).val = ((((C₁).points k).2)⁻¹).val.conjTranspose := by
  have h := siegelPoint_conjugate_matrix p q α β hα hβ i₀ k
  rw [compactUnitaryUniversal_point, compactUnitaryUniversal_point] at h
  have hi := congrArg (fun z : UnitaryCompactMatrixGroup p q ↦ unitaryBlockDiagonal z.1.val z.2.val)
    (map_inv (C₁).points k)
  exact unitary_blocks_conjugate p q _ _ _ _
    (h.trans (congrArg Matrix.conjTranspose hi))

/-- The compact coordinates, infinitesimal action and both conjugations are fixed
by the defining representation and the original real form. -/
def siegelMatrixCoordinates
    (F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q)
    (hγ : F.conjugation = (γu)) : UnitaryMatrixCoordinates F where
  compact := compactUnitaryFactorCoordinates p q
  lie := quaternionicSiegelMatrixCoordinates p q
  inclusion := siegelMatrix_inclusion p q
  adjoint k Y := by
    simpa only [Matrix.GeneralLinearGroup.coe_inv] using siegelMatrix_adjoint p q k Y
  compactConjugation k := by
    rw [hγ]
    simpa only [Matrix.GeneralLinearGroup.coe_inv] using
      siegelMatrix_compactConjugation p q α β hα hβ i₀ k
  lieConjugation Y := by
    rw [hγ, quaternionicSiegelUnitaryConjugation_lie]
    exact siegelMatrix_conjugation p q Y

end ClassicalFPP.SectionFive
