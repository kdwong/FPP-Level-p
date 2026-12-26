import ClassicalFPP.SectionFiveQuaternionicCutoffParameterMatrix
import ClassicalFPP.SectionFiveQuaternionicCentralizerEvaluation
import ClassicalFPP.SectionFiveQuaternionicFullCartan

/-! The actual rational centralizer of any original zero-one quaternionic grading. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

private theorem compactProductPoint_eval (r s : ℕ) {S : Type} [CommRing S] [Algebra ℂ S]
    (f : (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra r s) →ₐ[ℂ] S) :
    quaternionicCompactProductComplexEval r s
      (quaternionicCompactLeftPoint r s f) (quaternionicCompactRightPoint r s f) = f := by
  apply quaternionicCompactProductCoordinate_ext r s
  apply (quaternionicCompactBlockCoordinatesRing (Fin r) (Fin s) S).injective
  exact (quaternionicCompactProductComplexEval_blocks r s
    (quaternionicCompactLeftPoint r s f) (quaternionicCompactRightPoint r s f)).trans
      (quaternionicCompactProductMatrix_factor_points r s f).symm

variable {p q p₀ q₀ p₁ q₁ : ℕ}
  (e : Fin p ≃ Fin p₀ ⊕ Fin p₁) (d : Fin q ≃ Fin q₀ ⊕ Fin q₁)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "Coord" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q
local notation "Idx" => (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)

def quaternionicCutoffPartitionCoordinates : Fin p ⊕ Fin q → ℝ :=
  Sum.elim (symplecticCutoffUnsignedCoordinates e) (symplecticCutoffUnsignedCoordinates d)

def quaternionicCutoffPartitionGrading : quaternionicFullCartan ε hε :=
  quaternionicFullCartanParameter ε hε (quaternionicCutoffPartitionCoordinates e d)

abbrev quaternionicCutoffCentralizerCoordinateAlgebra : CommHopfAlgCat ℂ :=
  quaternionicLieCentralizerCoordinateAlgebra p q (quaternionicCutoffPartitionGrading e d).val

local notation "Q" => quaternionicCutoffCentralizerCoordinateAlgebra e d
local notation "H" => quaternionicCutoffPartitionGrading e d
local notation "D" => ((quaternionicSymplecticComplexification ε hε) (H).val).val
local notation "r" => (quaternionicLieCentralizerRestriction p q (H).val).hom.toAlgHom
local notation "J" => quaternionicLieCentralizerHopfIdeal p q (H).val
local notation "B" => quaternionicCutoffParameterAlgebra p₀ q₀ p₁ q₁

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
private local instance : CommRing Q := inferInstance
private local instance : Algebra ℂ Q := inferInstance
private local instance : HopfAlgebra ℂ Q := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

private theorem cutoffGrading_matrix_blocks {S : Type} [CommRing S] [Algebra ℂ S] :
    quaternionicCompactBlockCoordinatesRing (Fin p) (Fin q) S
      ((D).map (algebraMap ℂ S)) = Matrix.fromBlocks
        (Matrix.diagonal (fun i ↦ algebraMap ℝ S (symplecticCutoffSignedCoordinates e i))) 0 0
        (Matrix.diagonal (fun i ↦ algebraMap ℝ S (symplecticCutoffSignedCoordinates d i))) := by
  change quaternionicCompactBlockCoordinatesRing (Fin p) (Fin q) S
    ((((quaternionicSymplecticComplexification ε hε)
      (quaternionicDiagonalGrading ε hε (quaternionicCutoffPartitionCoordinates e d))).val).map _) = _
  rw [quaternionicDiagonalGrading_matrix]
  dsimp only [symplecticDiagonalParameter]
  rw [SectionFour.symplecticLevi_diagonal_matrix]
  have hc (x : ℝ) (hx : x = 0 ∨ x = 1) :
      algebraMap ℂ S (x : ℂ) = algebraMap ℝ S x := by
    rcases hx with rfl | rfl <;> simp
  have hl (j : Fin p) : algebraMap ℂ S (symplecticCutoffUnsignedCoordinates e j : ℂ) =
      algebraMap ℝ S (symplecticCutoffUnsignedCoordinates e j) := by
    apply hc
    dsimp only [symplecticCutoffUnsignedCoordinates]
    cases e j <;> simp
  have hr (j : Fin q) : algebraMap ℂ S (symplecticCutoffUnsignedCoordinates d j : ℂ) =
      algebraMap ℝ S (symplecticCutoffUnsignedCoordinates d j) := by
    apply hc
    dsimp only [symplecticCutoffUnsignedCoordinates]
    cases d j <;> simp
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
    simp [quaternionicCompactBlockCoordinatesRing, quaternionicCutoffPartitionCoordinates,
      SectionFour.nativeSignedDiagonal, symplecticCutoffSignedCoordinates,
      Matrix.diagonal_apply, Matrix.fromBlocks, hl, hr]

private theorem cutoffParameter_commutes :
    Commute ((quaternionicCompactProductMatrix p q).map
      (quaternionicCutoffParameterAmbientEval p₀ q₀ p₁ q₁ e d))
      ((D).map (algebraMap ℂ B)) := by
  let E := quaternionicCompactBlockCoordinatesRing (Fin p) (Fin q) B
  change _ * _ = _ * _
  apply E.injective
  rw [map_mul, map_mul, cutoffGrading_matrix_blocks]
  unfold quaternionicCutoffParameterAmbientEval
  rw [quaternionicCompactProductComplexEval_blocks]
  have hl := symplecticCutoffAssembly_commutes e
    (quaternionicCutoffParameterRetainedLeft p₀ q₀ p₁ q₁)
    (quaternionicCutoffParameterLeft p₀ q₀ p₁ q₁)
  have hr := symplecticCutoffAssembly_commutes d
    (quaternionicCutoffParameterRetainedRight p₀ q₀ p₁ q₁)
    (quaternionicCutoffParameterRight p₀ q₀ p₁ q₁)
  simpa only [quaternionicCutoffParameterFullLeft, quaternionicCutoffParameterFullRight,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, hl.eq, hr.eq]

/-- Evaluation on all cutoff factors descends to the actual original
compact centralizer quotient. -/
def quaternionicCutoffCentralizerParameterMap : Q →ₐ[ℂ] B :=
  quaternionicLieCentralizerEval p q (H).val
    (quaternionicCutoffParameterAmbientEval p₀ q₀ p₁ q₁ e d) (cutoffParameter_commutes e d)

theorem quaternionicCutoffCentralizerParameterMap_comp :
    (quaternionicCutoffCentralizerParameterMap e d).comp r =
      quaternionicCutoffParameterAmbientEval p₀ q₀ p₁ q₁ e d :=
  quaternionicLieCentralizerEval_comp p q (H).val _ _

private theorem cutoffUniversal_factor_commutes :
    Commute (quaternionicCompactLeftPoint p q r).val (Matrix.diagonal
      (fun i ↦ algebraMap ℝ Q (symplecticCutoffSignedCoordinates e i))) ∧
    Commute (quaternionicCompactRightPoint p q r).val (Matrix.diagonal
      (fun i ↦ algebraMap ℝ Q (symplecticCutoffSignedCoordinates d i))) := by
  have hc := quaternionicLieCentralizerUniversal_commutes p q (H).val
  change Commute ((quaternionicCompactProductMatrix p q).map r) ((D).map (algebraMap ℂ Q)) at hc
  have he := congrArg (quaternionicCompactBlockCoordinatesRing (Fin p) (Fin q) Q) hc.eq
  rw [map_mul, map_mul, quaternionicCompactProductMatrix_factor_points,
    cutoffGrading_matrix_blocks] at he
  constructor
  · change _ * _ = _ * _
    simpa only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
      Matrix.mul_zero, Matrix.zero_mul, add_zero] using congrArg Matrix.toBlocks₁₁ he
  · change _ * _ = _ * _
    simpa only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₂,
      Matrix.mul_zero, Matrix.zero_mul, zero_add] using congrArg Matrix.toBlocks₂₂ he

/-- The parameter comparison is injective on the actual original
centralizer coordinate algebra. -/
theorem quaternionicCutoffCentralizerParameterMap_injective :
    Function.Injective (quaternionicCutoffCentralizerParameterMap e d) := by
  obtain ⟨A, g, hA⟩ := exists_symplecticCutoffAssembly e
    (quaternionicCompactLeftPoint p q r) (cutoffUniversal_factor_commutes e d).1
  obtain ⟨C, h, hC⟩ := exists_symplecticCutoffAssembly d
    (quaternionicCompactRightPoint p q r) (cutoffUniversal_factor_commutes e d).2
  let f : quaternionicCutoffParameterBase p₀ q₀ →ₐ[ℂ] Q :=
    quaternionicCompactProductComplexEval p₀ q₀ A C
  let F := quaternionicCutoffParameterEval p₀ q₀ p₁ q₁ f g h
  have hfL : quaternionicCompactLeftPoint p₀ q₀ f = A :=
    Subtype.ext (quaternionicCompactLeftPoint_eval p₀ q₀ A C)
  have hfR : quaternionicCompactRightPoint p₀ q₀ f = C :=
    Subtype.ext (quaternionicCompactRightPoint_eval p₀ q₀ A C)
  have he : F.comp (quaternionicCutoffCentralizerParameterMap e d) = AlgHom.id ℂ Q := by
    apply Ideal.Quotient.algHom_ext ℂ
    change (F.comp (quaternionicCutoffCentralizerParameterMap e d)).comp r = (AlgHom.id ℂ Q).comp r
    rw [AlgHom.comp_assoc, quaternionicCutoffCentralizerParameterMap_comp]
    change (quaternionicCutoffParameterEval p₀ q₀ p₁ q₁ f g h).comp _ = r
    rw [quaternionicCutoffParameterAmbientEval_specialize, hfL, hfR, hA, hC]
    exact compactProductPoint_eval p q r
  exact (show Function.LeftInverse F (quaternionicCutoffCentralizerParameterMap e d) from
    fun x ↦ AlgHom.congr_fun he x).injective

/-- The actual cutoff centralizer is integral, hence reduced and connected. -/
theorem quaternionicCutoffCentralizerCoordinate_isDomain : IsDomain Q := by
  letI := quaternionicCutoffParameterAlgebra_isDomain p₀ q₀ p₁ q₁
  exact Function.Injective.isDomain (quaternionicCutoffCentralizerParameterMap e d)
    (quaternionicCutoffCentralizerParameterMap_injective e d)

end ClassicalFPP.SectionFive
