import ClassicalFPP.SectionSixCompactUnitaryRealPoints

/-! The precise real points of the rational compact unitary factor. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable (p q : ℕ)
local notation "L" => CompactUnitaryFactorAlgebra p q
local notation "c" => SectionFour.compactFactorSignedLevel p q 1
local notation "M" => Matrix (Fin (p + q)) (Fin (p + q)) ℂ

def compactUnitaryPointMatrix (f : L →ₐ[ℝ] ℝ) : M :=
  LinearMap.toMatrixAlgEquiv'
    (RationalComodule.atPoint (complexPoint L f) (compactUnitaryDefiningRepresentation p q))

theorem compactUnitaryPointMatrix_unitary (f : L →ₐ[ℝ] ℝ) :
    compactUnitaryPointMatrix p q f ∈ unitary M := by
  have hd : doubledRealForm (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) = 1 :=
    Matrix.fromBlocks_one
  have hreal : complexMatrixRealification (compactUnitaryPointMatrix p q f) =
      SectionFour.compactLeviPointMatrix (p + q) c ℝ f :=
    compactUnitaryDefiningRepresentation_realification p q f
  have hform : (complexMatrixRealification (compactUnitaryPointMatrix p q f)).transpose *
      doubledRealForm (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) *
        complexMatrixRealification (compactUnitaryPointMatrix p q f) =
      doubledRealForm (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) := by
    rw [hreal, hd]
    simpa only [mul_one] using SectionFour.compactLeviPointMatrix_orthogonal (p + q) c ℝ f
  have h := (realification_preserves_form_iff (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
    (compactUnitaryPointMatrix p q f)).mp hform
  have hstar : star (compactUnitaryPointMatrix p q f) * compactUnitaryPointMatrix p q f = 1 := by
    simpa only [Matrix.map_one _ (map_zero (algebraMap ℝ ℂ)) (map_one (algebraMap ℝ ℂ)),
      mul_one, one_mul] using h
  have hu : IsUnit (compactUnitaryPointMatrix p q f) := by
    rw [compactUnitaryPointMatrix, compactUnitaryDefiningRepresentation_point]
    exact (compactUnitaryFactorUniversal p q).isUnit.map (complexPoint L f).mapMatrix
  exact hu.mem_unitary_of_star_mul_self hstar

theorem compactUnitaryPointMatrix_commutes (f : L →ₐ[ℝ] ℝ) :
    Commute (compactUnitaryPointMatrix p q f) (complexRotationDiagonal c) := by
  apply (realification_commute_weightedRotation_iff c _).mp
  rw [compactUnitaryPointMatrix, compactUnitaryDefiningRepresentation_realification]
  simpa using SectionFour.compactLeviPointMatrix_commute_rotation (p + q) c ℝ f

theorem compactUnitaryPointMatrix_image (U : M) :
    (∃ f : L →ₐ[ℝ] ℝ, compactUnitaryPointMatrix p q f = U) ↔
      U ∈ unitary M ∧ Commute U (complexRotationDiagonal c) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨compactUnitaryPointMatrix_unitary p q f, compactUnitaryPointMatrix_commutes p q f⟩
  · rintro ⟨hu, hc⟩
    let R := complexMatrixRealification U
    have hd : doubledRealForm (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) = 1 := Matrix.fromBlocks_one
    have hD1 : (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℝ).map (algebraMap ℝ ℂ) = 1 :=
      Matrix.map_one _ (map_zero (algebraMap ℝ ℂ)) (map_one (algebraMap ℝ ℂ))
    have hO : R.transpose * R = 1 := by
      have h := (realification_preserves_form_iff
        (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) U).mpr (by
          simpa only [hD1, mul_one, one_mul] using (Unitary.mem_iff.mp hu).1)
      simpa only [hd, mul_one] using h
    have hMMt : R * R.transpose = 1 :=
      (Matrix.mem_orthogonalGroup_iff _ _).mp ((Matrix.mem_orthogonalGroup_iff' _ _).mpr hO)
    have hS : R ∈ Matrix.symplecticGroup (Fin (p + q)) ℝ := by
      apply SymplecticGroup.mem_iff.mpr
      calc
        R * Matrix.J (Fin (p + q)) ℝ * R.transpose =
            Matrix.J (Fin (p + q)) ℝ * (R * R.transpose) := by
          rw [(complexMatrixRealification_commute_J U).eq]
          change (Matrix.J (Fin (p + q)) ℝ * R) * R.transpose =
            Matrix.J (Fin (p + q)) ℝ * (R * R.transpose)
          exact mul_assoc _ _ _
        _ = _ := by rw [hMMt, mul_one]
    have hR : Commute R ((weightedRotation c).map (algebraMap ℝ ℝ)) := by
      simpa using (realification_commute_weightedRotation_iff c U).mpr hc
    let f := SectionFour.compactLeviCoordinateEval (p + q) c R hS hO hR
    refine ⟨f, ?_⟩
    rw [compactUnitaryPointMatrix, compactUnitaryDefiningRepresentation_real_point]
    change complexMatrixOfRealBlocks ((SectionFour.compactLeviGenericMatrix (p + q) c).map
      (SectionFour.compactLeviCoordinateEval (p + q) c R hS hO hR)) = U
    rw [SectionFour.compactLeviCoordinateEval_matrix]
    exact complexMatrixOfRealBlocks_realification U

theorem compactUnitaryPointMatrix_injective : Function.Injective (compactUnitaryPointMatrix p q) := by
  intro f g hfg
  have hR : SectionFour.compactLeviPointMatrix (p + q) c ℝ f =
      SectionFour.compactLeviPointMatrix (p + q) c ℝ g := by
    rw [← compactUnitaryDefiningRepresentation_realification p q f,
      ← compactUnitaryDefiningRepresentation_realification p q g]
    exact congrArg complexMatrixRealification hfg
  exact SectionFour.compactLeviCoordinate_ext (p + q) c hR

end ClassicalFPP.SectionSix
