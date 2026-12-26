import ClassicalFPP.SectionFiveQuaternionicSiegelLeviComparison
import ClassicalFPP.MatrixDiagonalCentralizerIdeal
import ClassicalFPP.SymplecticBlockDiagonal

/-! The universal matrix of the actual compact Siegel centralizer. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open Matrix ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "Idx" => Fin p ⊕ Fin q
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "H" => quaternionicSiegelGrading p q
local notation "Coord" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
local notation "B" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
local notation "r" => quaternionicSiegelCompactLeviRestriction p q

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance

/-- The defining matrix in the actual compact Siegel quotient. -/
def quaternionicSiegelLeviUniversalMatrix : Matrix (Idx ⊕ Idx) (Idx ⊕ Idx) B :=
  (quaternionicCompactProductMatrix p q).map (r).hom.toAlgHom

local notation "U" => quaternionicSiegelLeviUniversalMatrix p q

theorem quaternionicSiegelLeviUniversalMatrix_symplectic :
    U ∈ Matrix.symplecticGroup Idx B :=
  quaternionicCompactProductMatrix_symplectic p q (r).hom.toAlgHom

private theorem siegelGrading_diagonal :
    ((E) (H).val).val = Matrix.diagonal (nativeSignedDiagonal (fun _ : Idx ↦ (1 : ℂ))) := by
  change ((E) (quaternionicDiagonalGrading ε hε (fun _ ↦ 1))).val = _
  rw [quaternionicDiagonalGrading_matrix]
  exact symplecticLevi_diagonal_matrix _

private theorem siegelRestriction_zero_of_mem {x : Coord}
    (hx : x ∈ (quaternionicLieCentralizerHopfIdeal p q (H).val).toIdeal) :
    (r).hom.toAlgHom x = 0 :=
  (CommHopfAlgCat.mkQuotient_eq_zero_iff (CommHopfAlgCat.of ℂ Coord)
    (quaternionicLieCentralizerHopfIdeal p q (H).val) x).mpr hx

private theorem siegelUniversal_off_eigenspace (i j : Idx ⊕ Idx)
    (hij : nativeSignedDiagonal (fun _ : Idx ↦ (1 : ℂ)) i ≠
      nativeSignedDiagonal (fun _ : Idx ↦ (1 : ℂ)) j) : U i j = 0 := by
  apply siegelRestriction_zero_of_mem p q
  rw [quaternionicLieCentralizerHopfIdeal_toIdeal, siegelGrading_diagonal]
  exact matrixCentralizerIdeal_mem_entry_of_ne (quaternionicCompactProductMatrix p q)
    (nativeSignedDiagonal (fun _ : Idx ↦ (1 : ℂ))) i j hij

/-- The actual centralizer has no coefficients between the positive and negative symplectic halves. -/
theorem quaternionicSiegelLeviUniversalMatrix_block_diagonal :
    U = Matrix.fromBlocks (U).toBlocks₁₁ 0 0 (U).toBlocks₂₂ := by
  have h₁₂ : (U).toBlocks₁₂ = 0 := by
    ext i j
    exact siegelUniversal_off_eigenspace p q (.inl i) (.inr j) (by norm_num [nativeSignedDiagonal])
  have h₂₁ : (U).toBlocks₂₁ = 0 := by
    ext i j
    exact siegelUniversal_off_eigenspace p q (.inr i) (.inl j) (by norm_num [nativeSignedDiagonal])
  exact (Matrix.fromBlocks_toBlocks U).symm.trans (by rw [h₁₂, h₂₁])

theorem quaternionicSiegelLeviUniversalUpper_isUnit : IsUnit (U).toBlocks₁₁ :=
  symplectic_block_upper_isUnit U (quaternionicSiegelLeviUniversalMatrix_symplectic p q)
    (quaternionicSiegelLeviUniversalMatrix_block_diagonal p q)

theorem quaternionicSiegelLeviUniversalLower_eq_inverse_transpose :
    (U).toBlocks₂₂ = ((U).toBlocks₁₁⁻¹).transpose :=
  symplectic_block_lower_eq_inverse_transpose U
    (quaternionicSiegelLeviUniversalMatrix_symplectic p q)
    (quaternionicSiegelLeviUniversalMatrix_block_diagonal p q)

/-- The positive symplectic half of the actual universal matrix. -/
def quaternionicSiegelLeviUniversalGL : Matrix.GeneralLinearGroup Idx B :=
  Matrix.GeneralLinearGroup.mk'' (U).toBlocks₁₁
    ((Matrix.isUnit_iff_isUnit_det _).mp (quaternionicSiegelLeviUniversalUpper_isUnit p q))

theorem quaternionicSiegelLeviUniversalMatrix_eq_scalarLevi :
    U = Matrix.fromBlocks (quaternionicSiegelLeviUniversalGL p q).val 0 0
      ((quaternionicSiegelLeviUniversalGL p q)⁻¹).val.transpose := by
  rw [quaternionicSiegelLeviUniversalMatrix_block_diagonal,
    Matrix.GeneralLinearGroup.coe_inv,
    quaternionicSiegelLeviUniversalLower_eq_inverse_transpose]
  rfl

/-- The original compact factors remain separate in the positive symplectic half. -/
theorem quaternionicSiegelLeviUniversalUpper_cross_factors (i : Fin p) (j : Fin q) :
    (U).toBlocks₁₁ (.inl i) (.inr j) = 0 ∧ (U).toBlocks₁₁ (.inr j) (.inl i) = 0 := by
  constructor <;> change (r).hom.toAlgHom 0 = 0 <;> exact map_zero _

end ClassicalFPP.SectionFive
