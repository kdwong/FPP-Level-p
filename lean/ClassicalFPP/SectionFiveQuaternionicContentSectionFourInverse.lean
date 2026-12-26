import ClassicalFPP.SectionFiveQuaternionicContentSectionFourMap
import ClassicalFPP.SectionFourCompactFactorBlocks
import ClassicalFPP.SectionFiveQuaternionicCompactProductLeviEvaluation
import ClassicalFPP.ProductCoordinateTensor

/-! Splitting the Section 4 universal signed-level matrix into the two quaternionic factors. -/

noncomputable section

set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix Langlands.ClassicalAndExceptionalGroups ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ} (α : Weight p) (β : Weight q)
  (hα : Antitone α) (hβ : Antitone β)

local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (p + q)
  (quaternionicContentSignedLevelsFin α β)

/-- The Section 4 universal matrix on the original two-factor index set. -/
def quaternionicContentSectionFourUpperSum :
    Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) B :=
  Units.map (compactFactorMatrixBlocks p q B).toMonoidHom
    (compactLeviUniversalGeneralLinear (p + q)
      (quaternionicContentSignedLevelsFin α β))

include hα hβ

theorem quaternionicContentSectionFourUpperSum_off_diagonal :
    (quaternionicContentSectionFourUpperSum α β).val.toBlocks₁₂ = 0 ∧
      (quaternionicContentSectionFourUpperSum α β).val.toBlocks₂₁ = 0 := by
  constructor
  · ext i j
    change (compactLeviUniversalGeneralLinear (p + q)
      (quaternionicContentSignedLevelsFin α β)).val
        (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inr j)) = 0
    apply compactLeviUniversalGeneralLinear_entry_eq_zero
    have hi := quaternionicContentCoordinates_pos hα hβ (.inl i)
    have hj := quaternionicContentCoordinates_pos hα hβ (.inr j)
    simp only [quaternionicContentSignedLevelsFin, quaternionicContentSignedLevels,
      Function.comp_apply, finSumFinEquiv.symm_apply_apply,
      Sum.elim_inl, Sum.elim_inr]
    linarith
  · ext i j
    change (compactLeviUniversalGeneralLinear (p + q)
      (quaternionicContentSignedLevelsFin α β)).val
        (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inl j)) = 0
    apply compactLeviUniversalGeneralLinear_entry_eq_zero
    have hi := quaternionicContentCoordinates_pos hα hβ (.inr i)
    have hj := quaternionicContentCoordinates_pos hα hβ (.inl j)
    simp only [quaternionicContentSignedLevelsFin, quaternionicContentSignedLevels,
      Function.comp_apply, finSumFinEquiv.symm_apply_apply,
      Sum.elim_inl, Sum.elim_inr]
    linarith

def quaternionicContentSectionFourTopGL :
    Matrix.GeneralLinearGroup (Fin p) B :=
  compactBlockTopUnit (quaternionicContentSectionFourUpperSum α β)
    (quaternionicContentSectionFourUpperSum_off_diagonal α β hα hβ).1
    (quaternionicContentSectionFourUpperSum_off_diagonal α β hα hβ).2

def quaternionicContentSectionFourBottomGL :
    Matrix.GeneralLinearGroup (Fin q) B :=
  compactBlockBottomUnit (quaternionicContentSectionFourUpperSum α β)
    (quaternionicContentSectionFourUpperSum_off_diagonal α β hα hβ).1
    (quaternionicContentSectionFourUpperSum_off_diagonal α β hα hβ).2

theorem quaternionicContentSectionFourUpperSum_reassemble :
    (quaternionicContentSectionFourUpperSum α β).val =
      Matrix.fromBlocks (quaternionicContentSectionFourTopGL α β hα hβ).val 0 0
        (quaternionicContentSectionFourBottomGL α β hα hβ).val := by
  exact (congrArg (fun U : Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) B ↦ U.val)
    (compactBlockDiagonalUnit_reassemble
      (quaternionicContentSectionFourUpperSum α β)
      (quaternionicContentSectionFourUpperSum_off_diagonal α β hα hβ).1
      (quaternionicContentSectionFourUpperSum_off_diagonal α β hα hβ).2)).symm

theorem quaternionicContentSectionFourUpperSum_inverse :
    ((quaternionicContentSectionFourUpperSum α β)⁻¹).val =
      Matrix.fromBlocks ((quaternionicContentSectionFourTopGL α β hα hβ)⁻¹).val 0 0
        ((quaternionicContentSectionFourBottomGL α β hα hβ)⁻¹).val := by
  exact (congrArg (fun U : Matrix.GeneralLinearGroup (Fin p ⊕ Fin q) B ↦ (U⁻¹).val)
    (compactBlockDiagonalUnit_reassemble
      (quaternionicContentSectionFourUpperSum α β)
      (quaternionicContentSectionFourUpperSum_off_diagonal α β hα hβ).1
      (quaternionicContentSectionFourUpperSum_off_diagonal α β hα hβ).2)).symm

/-- The Section 4 upper matrix preserves the actual unsigned content levels. -/
theorem quaternionicContentSectionFourUpperSum_commutes_content :
    Commute (quaternionicContentSectionFourUpperSum α β).val
      (Matrix.diagonal (fun i : Fin p ⊕ Fin q ↦
        algebraMap ℝ B (quaternionicContentCoordinates α β i))) := by
  apply (matrix_commute_real_diagonal_iff
    (quaternionicContentSectionFourUpperSum α β).val
    (quaternionicContentCoordinates α β)).mpr
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change (compactLeviUniversalGeneralLinear (p + q)
        (quaternionicContentSignedLevelsFin α β)).val
          (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j)) = 0
      apply compactLeviUniversalGeneralLinear_entry_eq_zero
      simpa [quaternionicContentSignedLevelsFin, quaternionicContentSignedLevels]
        using hij

    | inr j =>
      exact congrFun (congrFun
        (quaternionicContentSectionFourUpperSum_off_diagonal α β hα hβ).1 i) j
  | inr i =>
    cases j with
    | inl j =>
      exact congrFun (congrFun
        (quaternionicContentSectionFourUpperSum_off_diagonal α β hα hβ).2 i) j
    | inr j =>
      change (compactLeviUniversalGeneralLinear (p + q)
        (quaternionicContentSignedLevelsFin α β)).val
          (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inr j)) = 0
      apply compactLeviUniversalGeneralLinear_entry_eq_zero
      simpa [quaternionicContentSignedLevelsFin, quaternionicContentSignedLevels]
        using hij

omit hα hβ in
private theorem blockLevi_commutes_signedDiagonal
    {I S : Type*} [Fintype I] [DecidableEq I] [CommRing S]
    (g : Matrix.GeneralLinearGroup I S) (D : Matrix I I S)
    (hD : D.transpose = D) (hg : Commute g.val D) :
    Commute (Matrix.fromBlocks g.val 0 0 (g⁻¹).val.transpose)
      (Matrix.fromBlocks D 0 0 (-D)) := by
  have hi : Commute (g⁻¹).val D := hg.units_inv_left
  have ht : Commute (g⁻¹).val.transpose D := by
    have h := congrArg Matrix.transpose hi.eq
    change (g⁻¹).val.transpose * D = D * (g⁻¹).val.transpose
    simpa only [Matrix.transpose_mul, hD] using h.symm
  change Matrix.fromBlocks g.val 0 0 (g⁻¹).val.transpose *
      Matrix.fromBlocks D 0 0 (-D) =
      Matrix.fromBlocks D 0 0 (-D) *
        Matrix.fromBlocks g.val 0 0 (g⁻¹).val.transpose
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, add_zero, hg.eq, ht.eq, Matrix.mul_neg, Matrix.neg_mul, neg_zero]

/-- Evaluation of the original compact product on the two Section 4 blocks. -/
def quaternionicContentSectionFourProductEval :
    (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q) →ₐ[ℂ] B :=
  quaternionicCompactProductLeviEval p q
    (quaternionicContentSectionFourTopGL α β hα hβ)
    (quaternionicContentSectionFourBottomGL α β hα hβ)

theorem quaternionicContentSectionFourProductEval_left :
    (quaternionicContentSectionFourProductEval α β hα hβ).comp
      (productCoordinateInl (quaternionicCompactCoordinateAlgebra p)
        (quaternionicCompactCoordinateAlgebra q)).toAlgHom =
    quaternionicCompactLeviComplexEval p
      (quaternionicContentSectionFourTopGL α β hα hβ) :=
  quaternionicCompactProductLeviEval_left p q
    (quaternionicContentSectionFourTopGL α β hα hβ)
    (quaternionicContentSectionFourBottomGL α β hα hβ)

theorem quaternionicContentSectionFourProductEval_right :
    (quaternionicContentSectionFourProductEval α β hα hβ).comp
      (productCoordinateInr (quaternionicCompactCoordinateAlgebra p)
        (quaternionicCompactCoordinateAlgebra q)).toAlgHom =
    quaternionicCompactLeviComplexEval q
      (quaternionicContentSectionFourBottomGL α β hα hβ) :=
  quaternionicCompactProductLeviEval_right p q
    (quaternionicContentSectionFourTopGL α β hα hβ)
    (quaternionicContentSectionFourBottomGL α β hα hβ)

/-- The evaluated product matrix consists of the two symplectic Levi matrices. -/
theorem quaternionicContentSectionFourProductEval_matrix :
    quaternionicCompactBlockCoordinatesRing (Fin p) (Fin q) B
      ((quaternionicCompactProductMatrix p q).map
        (quaternionicContentSectionFourProductEval α β hα hβ)) =
      Matrix.fromBlocks
        (scalarSymplecticLeviMatrix
          (quaternionicContentSectionFourTopGL α β hα hβ)) 0 0
        (scalarSymplecticLeviMatrix
          (quaternionicContentSectionFourBottomGL α β hα hβ)) :=
  quaternionicCompactProductLeviEval_blocks p q
    (quaternionicContentSectionFourTopGL α β hα hβ)
    (quaternionicContentSectionFourBottomGL α β hα hβ)

/-- In the ambient symplectic basis, the evaluated matrix is determined by the Section 4 upper block. -/
theorem quaternionicContentSectionFourProductEval_ambient :
    (quaternionicCompactProductMatrix p q).map
      (quaternionicContentSectionFourProductEval α β hα hβ) =
      Matrix.fromBlocks (quaternionicContentSectionFourUpperSum α β).val 0 0
        ((quaternionicContentSectionFourUpperSum α β)⁻¹).val.transpose := by
  let E := quaternionicCompactBlockCoordinatesRing (Fin p) (Fin q) B
  apply E.injective
  rw [quaternionicContentSectionFourProductEval_matrix α β hα hβ,
    quaternionicContentSectionFourUpperSum_reassemble α β hα hβ,
    quaternionicContentSectionFourUpperSum_inverse α β hα hβ]
  ext ((i | i) | (j | j)) ((k | k) | (l | l)) <;>
    simp [E, quaternionicCompactBlockCoordinatesRing,
      scalarSymplecticLeviMatrix, Matrix.fromBlocks]

/-- Evaluation on the Section 4 matrix satisfies the actual content-centralizer equations. -/
theorem quaternionicContentSectionFourProductEval_commutes_content :
    Commute ((quaternionicCompactProductMatrix p q).map
      (quaternionicContentSectionFourProductEval α β hα hβ))
      ((quaternionicContentMatrix α β).map
        (algebraMap ℂ B)) := by
  rw [quaternionicContentSectionFourProductEval_ambient α β hα hβ]
  let D : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) B :=
    Matrix.diagonal (fun i ↦ algebraMap ℝ B (quaternionicContentCoordinates α β i))
  have hD : D.transpose = D := Matrix.diagonal_transpose _
  have hH : (quaternionicContentMatrix α β).map (algebraMap ℂ B) =
      Matrix.fromBlocks D 0 0 (-D) := by
    rw [quaternionicContentMatrix_diagonal,
      Matrix.diagonal_map (map_zero (algebraMap ℂ B))]
    change Matrix.diagonal (fun i : (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q) ↦
        algebraMap ℂ B
          (nativeSignedDiagonal
            (fun k : Fin p ⊕ Fin q ↦ (quaternionicContentCoordinates α β k : ℂ)) i)) =
      Matrix.fromBlocks
        (Matrix.diagonal (fun i ↦ algebraMap ℝ B (quaternionicContentCoordinates α β i)))
        0 0
        (-(Matrix.diagonal (fun i ↦
          algebraMap ℝ B (quaternionicContentCoordinates α β i))))
    rw [Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
    congr 1
    funext i
    rcases i with i | i <;>
      simp only [nativeSignedDiagonal, Sum.elim_inl, Sum.elim_inr,
        map_neg]
    · exact IsScalarTower.algebraMap_apply ℝ ℂ B _
    · exact congrArg Neg.neg (IsScalarTower.algebraMap_apply ℝ ℂ B _)
  rw [hH]
  exact blockLevi_commutes_signedDiagonal
    (quaternionicContentSectionFourUpperSum α β) D hD
    (quaternionicContentSectionFourUpperSum_commutes_content α β hα hβ)

end ClassicalFPP.SectionFive
