import ClassicalFPP.SectionSixCompactUnitaryDefining
import ClassicalFPP.SectionFourSymplecticRealCompactCoordinates
import ClassicalFPP.SectionFourCompactLeviPoints
import ClassicalFPP.ComplexPointFamily

/-! The original real matrix action of the rational compact unitary factor. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem scalarCayley_realification_upper {J : Type*} [Fintype J] [LinearOrder J]
    (X : Matrix J J ℂ) :
    (SectionFour.scalarSymplecticCayley
      ((complexMatrixRealification X).map (algebraMap ℝ ℂ))).toBlocks₁₁ = X := by
  have hP : SectionFour.scalarSymplecticCayleyMatrix J ℂ = SectionFour.symplecticCayleyMatrix J := by
    ext i j
    exact Algebra.algebraMap_self_apply _
  have hR : SectionFour.scalarSymplecticCayleyInverse J ℂ = SectionFour.symplecticCayleyInverse J := by
    ext i j
    exact Algebra.algebraMap_self_apply _
  have hX : (complexMatrixRealification X).map (algebraMap ℝ ℂ) =
      Matrix.fromBlocks (fun i j ↦ ((X i j).re : ℂ)) (-(fun i j ↦ ((X i j).im : ℂ)))
        (fun i j ↦ ((X i j).im : ℂ)) (fun i j ↦ ((X i j).re : ℂ)) := by
    ext (i | i) (j | j) <;> simp [complexMatrixRealification]
  rw [SectionFour.scalarSymplecticCayley_apply, hP, hR, hX,
    SectionFour.symplecticCayley_compact_blocks]
  ext i j
  change ((X i j).re : ℂ) + Complex.I * ((X i j).im : ℂ) = X i j
  simpa only [mul_comm] using Complex.re_add_im (X i j)

theorem scalarCayley_real_matrix_upper {J : Type*} [Fintype J] [LinearOrder J]
    (M : Matrix (J ⊕ J) (J ⊕ J) ℝ) (hM : Commute M (Matrix.J J ℝ)) :
    (SectionFour.scalarSymplecticCayley (M.map (algebraMap ℝ ℂ))).toBlocks₁₁ =
      complexMatrixOfRealBlocks M := by
  obtain ⟨X, hX⟩ := exists_realification_of_commute_J M hM
  rw [← hX, scalarCayley_realification_upper, complexMatrixOfRealBlocks_realification]

variable (p q : ℕ)
local notation "L" => CompactUnitaryFactorAlgebra p q
local notation "c" => SectionFour.compactFactorSignedLevel p q 1

theorem compactUnitaryRealMatrix_commutes_J (f : L →ₐ[ℝ] ℝ) :
    Commute (SectionFour.compactLeviPointMatrix (p + q) c ℝ f) (Matrix.J (Fin (p + q)) ℝ) := by
  have hS := SymplecticGroup.mem_iff.mp (SectionFour.compactLeviPointMatrix_symplectic (p + q) c ℝ f)
  have hO := SectionFour.compactLeviPointMatrix_orthogonal (p + q) c ℝ f
  have h := congrArg (fun X : Matrix (Fin (p + q) ⊕ Fin (p + q))
      (Fin (p + q) ⊕ Fin (p + q)) ℝ ↦ X * SectionFour.compactLeviPointMatrix (p + q) c ℝ f) hS
  change _ * _ = _ * _
  simpa only [mul_assoc, hO, mul_one] using h

theorem compactUnitaryDefiningRepresentation_real_point (f : L →ₐ[ℝ] ℝ) :
    LinearMap.toMatrixAlgEquiv'
      (RationalComodule.atPoint (complexPoint L f) (compactUnitaryDefiningRepresentation p q)) =
      complexMatrixOfRealBlocks (SectionFour.compactLeviPointMatrix (p + q) c ℝ f) := by
  rw [compactUnitaryDefiningRepresentation_point]
  change (SectionFour.compactLeviUniversalGeneralLinear (p + q) c).val.map (complexPoint L f) = _
  rw [SectionFour.compactLeviUniversalGeneralLinear_matrix]
  change ((SectionFour.scalarSymplecticCayley
    (SectionFour.compactLeviComplexDefiningMatrix (p + q) c)).map (complexPoint L f)).toBlocks₁₁ = _
  rw [SectionFour.scalarSymplecticCayley_map]
  have hM : (SectionFour.compactLeviComplexDefiningMatrix (p + q) c).map (complexPoint L f) =
      (SectionFour.compactLeviPointMatrix (p + q) c ℝ f).map (algebraMap ℝ ℂ) := by
    ext i j
    change complexPoint L f ((1 : ℂ) ⊗ₜ[ℝ] SectionFour.compactLeviGenericMatrix (p + q) c i j) = _
    simp only [complexPoint_tmul, one_mul]
    rfl
  rw [hM]
  exact scalarCayley_real_matrix_upper _ (compactUnitaryRealMatrix_commutes_J p q f)

theorem compactUnitaryDefiningRepresentation_realification (f : L →ₐ[ℝ] ℝ) :
    complexMatrixRealification (LinearMap.toMatrixAlgEquiv'
      (RationalComodule.atPoint (complexPoint L f) (compactUnitaryDefiningRepresentation p q))) =
      SectionFour.compactLeviPointMatrix (p + q) c ℝ f := by
  rw [compactUnitaryDefiningRepresentation_real_point]
  obtain ⟨X, hX⟩ := exists_realification_of_commute_J _ (compactUnitaryRealMatrix_commutes_J p q f)
  rw [← hX, complexMatrixOfRealBlocks_realification]

end ClassicalFPP.SectionSix
