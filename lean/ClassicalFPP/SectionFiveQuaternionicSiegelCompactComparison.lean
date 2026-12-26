import ClassicalFPP.SectionFiveQuaternionicSiegelCentralizerUniversal
import ClassicalFPP.SectionFiveQuaternionicCompactProductLeviEvaluation
import ClassicalFPP.SectionFiveQuaternionicContentSectionFourEmbedding
import ClassicalFPP.SectionFiveQuaternionicContentLeviFiniteType
import ClassicalFPP.SectionSixCompactUnitaryCoordinates

/-! Coordinate-algebra comparison of the actual compact Siegel centralizer with the unitary factor. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 150000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open Matrix ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
private local instance siegelCompactComparisonOrder : LinearOrder (Fin p ⊕ Fin q) :=
  inferInstanceAs (LinearOrder (Fin p ⊕ₗ Fin q))
local notation "Idx" => Fin p ⊕ Fin q
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "H" => quaternionicSiegelGrading p q
local notation "Coord" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
local notation "Q" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
local notation "S" => ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra p q
local notation "r" => quaternionicSiegelCompactLeviRestriction p q
local notation "U" => quaternionicSiegelLeviUniversalMatrix p q
local notation "G" => quaternionicSiegelLeviUniversalGL p q
local notation "V" => compactFactorUniversalBlocks p q 1
local notation "c" => compactFactorSignedLevel p q 1

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicCompactProductMatrix compactLeviHopfIdeal quaternionicCompactHopfIdeal

private local instance : CommRing Coord := inferInstance
private local instance : Algebra ℂ Coord := inferInstance
private local instance : CommRing Q := inferInstance
private local instance : Algebra ℂ Q := inferInstance

/-- Evaluation of the original compact product on the standard unitary compact factor. -/
def quaternionicSiegelCompactProductEval : Coord →ₐ[ℂ] S :=
  quaternionicCompactProductLeviEval p q
    (compactFactorTopGeneralLinear p q 1 zero_lt_one)
    (compactFactorBottomGeneralLinear p q 1 zero_lt_one)

theorem quaternionicSiegelCompactProductEval_matrix :
    (quaternionicCompactProductMatrix p q).map (quaternionicSiegelCompactProductEval p q) =
      Matrix.fromBlocks (V).val 0 0 ((V)⁻¹).val.transpose := by
  rw [quaternionicSiegelCompactProductEval, quaternionicCompactProductLeviEval_matrix,
    ← compactFactorUniversalBlocks_reassemble p q 1 zero_lt_one,
    ← compactFactorUniversalBlocks_inverse p q 1 zero_lt_one]

attribute [local irreducible] quaternionicSiegelCompactProductEval

private theorem siegelCompactProductEval_commutes :
    Commute ((quaternionicCompactProductMatrix p q).map (quaternionicSiegelCompactProductEval p q))
      ((symplecticBlockGrading Idx).map (algebraMap ℂ S)) := by
  rw [quaternionicSiegelCompactProductEval_matrix]
  have hg : (symplecticBlockGrading Idx).map (algebraMap ℂ S) =
      Matrix.fromBlocks (1 : Matrix Idx Idx S) 0 0 (-1) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [symplecticBlockGrading, Matrix.fromBlocks, Matrix.map_apply,
        Matrix.one_apply, hij, TensorProduct.neg_tmul, Algebra.TensorProduct.one_def]
  rw [hg]
  change Matrix.fromBlocks (V).val 0 0 ((V)⁻¹).val.transpose *
      Matrix.fromBlocks 1 0 0 (-1) =
    Matrix.fromBlocks 1 0 0 (-1) *
      Matrix.fromBlocks (V).val 0 0 ((V)⁻¹).val.transpose
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero, neg_zero]

theorem quaternionicSiegelCentralizerIdeal_le_productEval_ker :
    (quaternionicLieCentralizerHopfIdeal p q (H).val).toIdeal ≤
      RingHom.ker (quaternionicSiegelCompactProductEval p q).toRingHom := by
  rw [quaternionicLieCentralizerHopfIdeal_toIdeal, quaternionicSiegelGrading_matrix]
  exact (matrixCentralizerIdeal_le_ker_iff (quaternionicCompactProductMatrix p q)
    (symplecticBlockGrading Idx) (quaternionicSiegelCompactProductEval p q)).mpr
      (siegelCompactProductEval_commutes p q)

/-- Evaluation of the actual compact quotient on the standard unitary factor. -/
def quaternionicSiegelCompactReverse : Q →ₐ[ℂ] S :=
  quotientAlgHom (T := Coord)
    (quaternionicLieCentralizerHopfIdeal p q (H).val)
    (quaternionicSiegelCompactProductEval p q)
    (quaternionicSiegelCentralizerIdeal_le_productEval_ker p q)

theorem quaternionicSiegelCompactReverse_comp_restriction :
    (quaternionicSiegelCompactReverse p q).comp (r).hom.toAlgHom =
      quaternionicSiegelCompactProductEval p q :=
  Ideal.Quotient.liftₐ_comp _ _ _

theorem quaternionicSiegelCompactReverse_matrix :
    (U).map (quaternionicSiegelCompactReverse p q) =
      Matrix.fromBlocks (V).val 0 0 ((V)⁻¹).val.transpose := by
  rw [quaternionicSiegelLeviUniversalMatrix, Matrix.map_map,
    ← AlgHom.coe_comp, quaternionicSiegelCompactReverse_comp_restriction]
  exact quaternionicSiegelCompactProductEval_matrix p q

/-- The actual upper symplectic half in the standard finite unitary index set. -/
def quaternionicSiegelLeviUniversalFinGL : Matrix.GeneralLinearGroup (Fin (p + q)) Q :=
  Matrix.GeneralLinearGroup.mk''
    ((U).toBlocks₁₁.submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
    ((Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_submatrix_equiv finSumFinEquiv.symm finSumFinEquiv.symm).mpr
        (quaternionicSiegelLeviUniversalUpper_isUnit p q)))

private theorem siegelUniversalFinGL_commutes :
    Commute (quaternionicSiegelLeviUniversalFinGL p q).val
      (Matrix.diagonal (fun i ↦ algebraMap ℝ Q (c i))) := by
  apply (matrix_commute_real_diagonal_iff _ c).mpr
  intro i j hij
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  change (U).toBlocks₁₁ (finSumFinEquiv.symm (finSumFinEquiv i))
    (finSumFinEquiv.symm (finSumFinEquiv j)) = 0
  simp only [finSumFinEquiv.symm_apply_apply]
  simp only [compactFactorSignedLevel, Function.comp_apply,
    finSumFinEquiv.symm_apply_apply] at hij
  cases i with
  | inl i =>
    cases j with
    | inl j => exact False.elim (hij rfl)
    | inr j => exact (quaternionicSiegelLeviUniversalUpper_cross_factors p q i j).1
  | inr i =>
    cases j with
    | inl j => exact (quaternionicSiegelLeviUniversalUpper_cross_factors p q j i).2
    | inr j => exact False.elim (hij rfl)

/-- Evaluation of the standard compact unitary factor on the actual quotient's upper block. -/
def quaternionicSiegelCompactForward : S →ₐ[ℂ] Q :=
  compactLeviComplexCoordinateEval (p + q) c (quaternionicSiegelLeviUniversalFinGL p q)
    (siegelUniversalFinGL_commutes p q)

theorem quaternionicSiegelCompactForward_upper :
    (compactUnitaryFactorUniversal p q).val.map (quaternionicSiegelCompactForward p q) =
      (quaternionicSiegelLeviUniversalFinGL p q).val :=
  compactLeviComplexCoordinateEval_upperBlock (p + q) c
    (quaternionicSiegelLeviUniversalFinGL p q) (siegelUniversalFinGL_commutes p q)

attribute [local irreducible] quaternionicSiegelCompactForward quaternionicSiegelCompactReverse

theorem quaternionicSiegelCompactForward_upper_unit :
    Matrix.GeneralLinearGroup.map (quaternionicSiegelCompactForward p q).toRingHom V = G := by
  apply Units.ext
  ext i j
  have h := congrArg (fun M ↦ M (finSumFinEquiv i) (finSumFinEquiv j))
    (quaternionicSiegelCompactForward_upper p q)
  simpa [compactFactorUniversalBlocks, compactFactorMatrixBlocks,
    quaternionicSiegelLeviUniversalFinGL, quaternionicSiegelLeviUniversalGL,
    compactUnitaryFactorUniversal] using h

theorem quaternionicSiegelCompactForward_matrix :
    (Matrix.fromBlocks (V).val 0 0 ((V)⁻¹).val.transpose).map
      (quaternionicSiegelCompactForward p q) = U :=
  (blockLevi_map (quaternionicSiegelCompactForward p q).toRingHom V G
    (quaternionicSiegelCompactForward_upper_unit p q)).trans
      (quaternionicSiegelLeviUniversalMatrix_eq_scalarLevi p q).symm

theorem quaternionicSiegelCompactForward_comp_reverse :
    (quaternionicSiegelCompactForward p q).comp (quaternionicSiegelCompactReverse p q) =
      AlgHom.id ℂ Q := by
  apply Ideal.Quotient.algHom_ext ℂ
  apply quaternionicCompactProductCoordinate_ext p q
  change (U).map ((quaternionicSiegelCompactForward p q).comp
    (quaternionicSiegelCompactReverse p q)) = U
  rw [AlgHom.coe_comp, ← Matrix.map_map, quaternionicSiegelCompactReverse_matrix,
    quaternionicSiegelCompactForward_matrix]

private theorem siegelCompactReverse_upper_unit :
    Matrix.GeneralLinearGroup.map (quaternionicSiegelCompactReverse p q).toRingHom G = V := by
  apply Units.ext
  ext i j
  exact congrArg (fun M ↦ M (.inl i) (.inl j)) (quaternionicSiegelCompactReverse_matrix p q)

private theorem siegelCompactReverse_upper_fin :
    (quaternionicSiegelLeviUniversalFinGL p q).val.map (quaternionicSiegelCompactReverse p q) =
      (compactUnitaryFactorUniversal p q).val := by
  ext i j
  have h := congrArg (fun W : Matrix.GeneralLinearGroup Idx S ↦
    W.val (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) (siegelCompactReverse_upper_unit p q)
  simpa [quaternionicSiegelLeviUniversalFinGL, quaternionicSiegelLeviUniversalGL,
    compactFactorUniversalBlocks, compactFactorMatrixBlocks, compactUnitaryFactorUniversal] using h

theorem quaternionicSiegelCompactReverse_comp_forward :
    (quaternionicSiegelCompactReverse p q).comp (quaternionicSiegelCompactForward p q) =
      AlgHom.id ℂ S :=
  coordinate_inverse_comp_of_matrix (compactUnitaryFactorUniversal p q).val
    (quaternionicSiegelLeviUniversalFinGL p q).val
    (quaternionicSiegelCompactForward p q) (quaternionicSiegelCompactReverse p q)
    (fun a b h ↦ compactLeviBlockCoordinate_ext (p + q) c S h)
    (quaternionicSiegelCompactForward_upper p q) (siegelCompactReverse_upper_fin p q)

/-- The actual compact Siegel quotient has the standard compact unitary coordinate algebra. -/
def quaternionicSiegelCompactCoordinateEquiv : Q ≃ₐ[ℂ] S :=
  AlgEquiv.ofAlgHom (quaternionicSiegelCompactReverse p q) (quaternionicSiegelCompactForward p q)
    (quaternionicSiegelCompactReverse_comp_forward p q)
    (quaternionicSiegelCompactForward_comp_reverse p q)

theorem quaternionicSiegelCompactCoordinate_isDomain : IsDomain Q := by
  letI := compactLeviComplexCoordinate_isDomain (p + q) c
  exact Function.Injective.isDomain (quaternionicSiegelCompactCoordinateEquiv p q)
    (quaternionicSiegelCompactCoordinateEquiv p q).injective

theorem quaternionicSiegelCompactCoordinate_connected (e : Q) (he : e * e = e) :
    e = 0 ∨ e = 1 := by
  letI := quaternionicSiegelCompactCoordinate_isDomain p q
  have hz : e * (e - 1) = 0 := by rw [mul_sub, he, mul_one, sub_self]
  exact (mul_eq_zero.mp hz).imp_right (fun h ↦ sub_eq_zero.mp h)

theorem quaternionicSiegelCompactCoordinate_points : AlgebraicPointsSeparate Q := by
  letI := quaternionicSiegelCompactCoordinate_isDomain p q
  letI : Algebra.FiniteType ℂ Coord := quaternionicCompactProductCoordinate_finiteType
  letI : Algebra.FiniteType ℂ Q := Algebra.FiniteType.of_surjective (r).hom.toAlgHom
    (quaternionicLieCentralizerRestriction_surjective p q (H).val)
  exact algebraicPointsSeparate_of_reduced_finiteType _

end ClassicalFPP.SectionFive
