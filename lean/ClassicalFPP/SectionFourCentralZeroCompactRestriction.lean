import ClassicalFPP.SectionFourCompactProductDefiningMatrices
import ClassicalFPP.ScalarSymplecticCayleyAxes
import ClassicalFPP.SectionFourZeroFactorTypes
import ClassicalFPP.SectionFourZeroGradePair
import ClassicalFPP.SectionFourCentralOrdinaryCommonPair

/-! The actual restriction of the zero-content compact factor to the
full common compact Cartan. -/

noncomputable section
open Matrix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionFour

theorem zeroGradeCoordinateEquiv_symm_restriction
    {r : ℕ} (c : Fin r → ℝ) (hc : c = 0) :
    (zeroGradeCoordinateEquiv c hc).symm.toBialgHom = compactLeviComplexRestriction r c := by
  subst c
  exact compactConstantLevelOriginalEquiv_restriction r 0

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) (mu : Fin n → ℤ)
local notation "c" => signedContent mu
local notation "e" => zeroContentProductAxes c
local notation "r" => (contentLevelIndexSet c 0).card
local notation "c₂" => c ∘ (e).symm ∘ Sum.inr
local notation "Phi" => zeroContentProductComplexHopfEquiv c
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "L" => centralOriginalCommonLeviComplexRestriction s hs mu
local notation "right" => originalCompactProductRightCoordinate n c (e) (Phi)
local notation "axes" => (fun i : Fin r ↦ (e).symm (.inr i))

/-- The coordinate map of the prescribed zero-content compact factor.
It is formed from the actual compact product and original zero-grade
identification; no representation or character comparison is assumed. -/
def centralZeroCompactRestriction :
    (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r) →ₐc[ℂ] T :=
  (L).comp ((right).comp
    (zeroGradeCoordinateEquiv (c₂) (zeroContentProductAxes_zero_grading c)).symm.toBialgHom)

/-- Both actual compact inclusions give the same original defining
matrix on the common compact Cartan. -/
theorem centralCommon_content_definingMatrix :
    (compactLeviComplexDefiningMatrix n c).map (L) =
      (compactComplexDefiningMatrix n).map (centralOriginalCommonComplexRestriction s hs mu) := by
  ext i j
  have hm := congrArg
    (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n)
      (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) ↦ (L) (X i j))
    (compactLeviComplexDefiningMatrix_restriction n c)
  have hc := congrArg
    (fun f : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐc[ℂ] T ↦
      f (compactComplexDefiningMatrix n i j))
    (centralOriginalCommonLeviComplex_comp s hs mu)
  exact hm.trans hc

/-- The full defining matrix of the zero-content compact factor is
the literal submatrix on the original zero-content symplectic axes. -/
theorem centralZeroCompactRestriction_definingMatrix :
    (compactComplexDefiningMatrix r).map (centralZeroCompactRestriction s hs mu) =
      ((compactComplexDefiningMatrix n).map
        (centralOriginalCommonComplexRestriction s hs mu)).submatrix
        (Sum.map (axes) (axes)) (Sum.map (axes) (axes)) := by
  have hzero : (compactComplexDefiningMatrix r).map
      (zeroGradeCoordinateEquiv (c₂) (zeroContentProductAxes_zero_grading c)).symm.toBialgHom =
        compactLeviComplexDefiningMatrix r (c₂) := by
    rw [zeroGradeCoordinateEquiv_symm_restriction]
    exact (compactLeviComplexDefiningMatrix_restriction r (c₂)).symm
  have hright := originalCompactProductRightCoordinate_definingMatrix c (e) (Phi)
    (zeroContentProductComplexHopfEquiv_matrix c)
  calc
    _ = (((compactComplexDefiningMatrix r).map
        (zeroGradeCoordinateEquiv (c₂) (zeroContentProductAxes_zero_grading c)).symm.toBialgHom).map
          (right)).map (L) := rfl
    _ = ((compactLeviComplexDefiningMatrix r (c₂)).map (right)).map (L) := by rw [hzero]
    _ = ((compactLeviComplexDefiningMatrix n c).submatrix
        (Sum.map (axes) (axes)) (Sum.map (axes) (axes))).map (L) := by rw [hright]
    _ = ((compactLeviComplexDefiningMatrix n c).map (L)).submatrix
        (Sum.map (axes) (axes)) (Sum.map (axes) (axes)) := rfl
    _ = _ := by rw [centralCommon_content_definingMatrix s hs mu]

/-- The original native compact block of the zero-content factor is
the same submatrix of the full common compact restriction. -/
theorem centralZeroCompactRestriction_nativeMatrix :
    ((compactUniversalCayleyMatrix r).toBlocks₂₂).map (centralZeroCompactRestriction s hs mu) =
      (((compactUniversalCayleyMatrix n).toBlocks₂₂).map
        (centralOriginalCommonComplexRestriction s hs mu)).submatrix (axes) (axes) := by
  have h := congrArg
    (fun X : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) T ↦
      (scalarSymplecticCayley X).toBlocks₂₂)
    (centralZeroCompactRestriction_definingMatrix s hs mu)
  rw [scalarSymplecticCayley_native_submatrix] at h
  have hz : ((compactUniversalCayleyMatrix r).toBlocks₂₂).map
      (centralZeroCompactRestriction s hs mu) =
      (scalarSymplecticCayley ((compactComplexDefiningMatrix r).map
        (centralZeroCompactRestriction s hs mu))).toBlocks₂₂ :=
    congrArg (fun X : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) T ↦ X.toBlocks₂₂)
      (scalarSymplecticCayley_map (centralZeroCompactRestriction s hs mu).toAlgHom
        (compactComplexDefiningMatrix r))
  have hn : (scalarSymplecticCayley ((compactComplexDefiningMatrix n).map
      (centralOriginalCommonComplexRestriction s hs mu))).toBlocks₂₂ =
      ((compactUniversalCayleyMatrix n).toBlocks₂₂).map
        (centralOriginalCommonComplexRestriction s hs mu) :=
    (congrArg (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) T ↦ X.toBlocks₂₂)
      (scalarSymplecticCayley_map (centralOriginalCommonComplexRestriction s hs mu).toAlgHom
        (compactComplexDefiningMatrix n))).symm
  exact hz.trans (h.trans (congrArg
    (fun X : Matrix (Fin n) (Fin n) T ↦ X.submatrix (axes) (axes)) hn))

end ClassicalFPP.SectionFour
