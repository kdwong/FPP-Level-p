import ClassicalFPP.SectionFourCompactRadicalTrace
import ClassicalFPP.SectionFourOriginalNoncompactTrace
import ClassicalFPP.SectionFourCoarseContentParabolic
import ClassicalFPP.SectionFourCoarseRhoShift
import ClassicalFPP.ParabolicCompactDegree
import ClassicalFPP.ParabolicRhoTrace

/-! The actual nilradical half-sum in native original Cartan coordinates. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators Classical

set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ

private theorem compact_diagonal_eq_full (v : Fin n → ℂ) :
    ((originalNativeCompactLieEquiv n).symm (Matrix.diagonal v)).val =
      ((originalNativeFullCartanCoordinates n).symm v).val := by
  apply (originalNativeSymplecticMatrixCoordinates n).lie.injective
  change (originalNativeSymplecticMatrixCoordinates n).lie
    ((originalNativeCompactLieEquiv n).symm (Matrix.diagonal v)).val =
      (originalNativeSymplecticMatrixCoordinates n).lie
        ((originalNativeFullCartanCoordinates n).symm v).val
  rw [originalNativeCompactLieEquiv_coordinates,
    (originalNativeCompactLieEquiv n).apply_symm_apply]
  apply Subtype.ext
  rw [originalNativeFullCartan_matrix,
    (originalNativeFullCartanCoordinates n).apply_symm_apply, symplecticLevi_diagonal_matrix]

section Adapted

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (c : Fin n → ℝ) (hc : c ≠ 0)
  (hadapt : ∀ α : (originalNativeFullCartan n).root,
    (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
      0 ≤ (α.1 (originalNativeFullCartanParameter n c)).re)
local notation "Q" => originalAdaptedGradingParabolic n μ hμ c hc hadapt
local notation "Krad" => originalCompactGradedRadical n c
local notation "Prad" => originalNoncompactGradedRadical n c

private def adaptedCompactRadicalCarrierEquiv :
    ((P).k.comap (Q).u.incl) ≃ₗ[ℂ] Krad where
  toFun X := ⟨⟨X.val.val, X.property⟩, X.val.property⟩
  invFun X := ⟨⟨X.val.val, X.property⟩, X.val.property⟩
  left_inv X := Subtype.ext (Subtype.ext rfl)
  right_inv X := Subtype.ext (Subtype.ext rfl)
  map_add' X Y := Subtype.ext (Subtype.ext rfl)
  map_smul' z X := Subtype.ext (Subtype.ext rfl)

private def adaptedNoncompactRadicalCarrierEquiv :
    (Q).noncompactRadicalSubspace ≃ₗ[ℂ] Prad where
  toFun X := ⟨X.val.val, X.val.property, X.property⟩
  invFun X := ⟨⟨X.val, X.property.1⟩, X.property.2⟩
  left_inv X := Subtype.ext (Subtype.ext rfl)
  right_inv X := Subtype.ext rfl
  map_add' X Y := Subtype.ext rfl
  map_smul' z X := Subtype.ext rfl

/-- The actual Cartan decomposition of the original adapted nilradical. -/
def originalAdaptedRadicalCartanEquiv : (Krad × Prad) ≃ₗ[ℂ] (Q).u :=
  (LinearEquiv.prodCongr
    (adaptedCompactRadicalCarrierEquiv n μ hμ c hc hadapt).symm
    (adaptedNoncompactRadicalCarrierEquiv n μ hμ c hc hadapt).symm).trans
      (Q).radicalCartanEquiv

/-- The decomposition is addition in the original ambient Lie algebra. -/
@[simp] theorem originalAdaptedRadicalCartanEquiv_apply (X : Krad) (Y : Prad) :
    (originalAdaptedRadicalCartanEquiv n μ hμ c hc hadapt (X, Y) : g) =
      (X.val : g) + Y.val := rfl

/-- The actual full radical trace is the sum of the compact and
noncompact coefficients, for every nonzero adapted real grading. -/
theorem originalAdaptedGrading_radical_trace (v : Fin n → ℂ) :
    LinearMap.trace ℂ (Q).u ((Q).radicalAction
      (LieSubalgebra.inclusion ((Q).cartan_le_levi.trans (Q).levi_le_parabolic)
        ((originalNativeFullCartanCoordinates n).symm v))) =
      ∑ i, (((∑ j, gradingSign (c i - c j)) +
        symplecticRadicalWeightCoefficient c i : ℤ) : ℂ) * v i := by
  let E := originalAdaptedRadicalCartanEquiv n μ hμ c hc hadapt
  let A := (Q).radicalAction
    (LieSubalgebra.inclusion ((Q).cartan_le_levi.trans (Q).levi_le_parabolic)
      ((originalNativeFullCartanCoordinates n).symm v))
  let B := LinearMap.prodMap (originalCompactRadicalCartanAction n c v)
    (originalNoncompactRadicalCartanAction n c v)
  have hint (X : Krad × Prad) : E (B X) = A (E X) := by
    apply Subtype.ext
    change (E (B X) : g) = ((Q).radicalAction _ (E X) : g)
    rw [(Q).radical_lie]
    change ((originalCompactRadicalCartanAction n c v X.1).val : g) +
      (originalNoncompactRadicalCartanAction n c v X.2).val =
        ⁅((originalNativeFullCartanCoordinates n).symm v).val, (X.1.val : g) + X.2.val⁆
    rw [originalCompactRadicalCartanAction_bracket,
      originalNoncompactRadicalCartanAction_bracket, compact_diagonal_eq_full]
    exact (LieRing.lie_add _ _ _).symm
  have hconj : E.conj B = A := by
    apply LinearMap.ext
    intro X
    change E (B (E.symm X)) = A X
    simpa only [E.apply_symm_apply] using hint (E.symm X)
  change LinearMap.trace ℂ (Q).u A = _
  rw [← hconj, LinearMap.trace_conj']
  change LinearMap.trace ℂ (Krad × Prad) (LinearMap.prodMap _ _) = _
  rw [LinearMap.trace_prodMap', originalCompactRadicalCartanAction_trace,
    originalNoncompactRadicalCartanAction_trace, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Int.cast_add, add_mul]

/-- Coordinates of the actual nilradical half-sum on the original Cartan. -/
theorem originalAdaptedGrading_rhoU (v : Fin n → ℂ) :
    (Q).rhoU ((originalNativeFullCartanCoordinates n).symm v) =
      (1 / 2 : ℂ) * ∑ i, (((∑ j, gradingSign (c i - c j)) +
        symplecticRadicalWeightCoefficient c i : ℤ) : ℂ) * v i := by
  rw [← (Q).leviRhoUCharacter_restrict]
  change (1 / 2 : ℂ) * LinearMap.trace ℂ (Q).u ((Q).radicalAction
    (LieSubalgebra.inclusion ((Q).cartan_le_levi.trans (Q).levi_le_parabolic)
      ((originalNativeFullCartanCoordinates n).symm v))) = _
  rw [originalAdaptedGrading_radical_trace]

/-- The same coefficients compute the actual Levi trace character. -/
theorem originalAdaptedGrading_leviRhoUCharacter (v : Fin n → ℂ) :
    (Q).leviRhoUCharacter (LieSubalgebra.inclusion (Q).cartan_le_levi
      ((originalNativeFullCartanCoordinates n).symm v)) =
      (1 / 2 : ℂ) * ∑ i, (((∑ j, gradingSign (c i - c j)) +
        symplecticRadicalWeightCoefficient c i : ℤ) : ℂ) * v i := by
  rw [(Q).leviRhoUCharacter_restrict, originalAdaptedGrading_rhoU]

/-- Restriction of the actual half-sum to the fixed original compact Cartan. -/
theorem originalAdaptedGrading_rhoU_compact (T : originalNativeCompactCartan n) :
    (Q).rhoU (originalNativeCartanEquiv n T) =
      (1 / 2 : ℂ) * ∑ i, (((∑ j, gradingSign (c i - c j)) +
        symplecticRadicalWeightCoefficient c i : ℤ) : ℂ) *
          originalNativeCompactCartanCoordinates n T i := by
  have h := originalAdaptedGrading_rhoU n μ hμ c hc hadapt
    (originalNativeCompactCartanCoordinates n T)
  have he : (originalNativeFullCartanCoordinates n).symm
      (originalNativeCompactCartanCoordinates n T) = originalNativeCartanEquiv n T := by
    rw [← originalNativeCartanEquiv_coordinates,
      (originalNativeFullCartanCoordinates n).symm_apply_apply]
  rw [he] at h
  exact h

/-- Each native compact Cartan coefficient of the actual half-sum. -/
theorem originalAdaptedGrading_rhoU_coordinates (i : Fin n) :
    originalNativeCompactWeightCoordinates n
      ((Q).rhoU.comp (originalNativeCartanEquiv n).toLinearMap) i =
      (1 / 2 : ℂ) * (((∑ j, gradingSign (c i - c j)) +
        symplecticRadicalWeightCoefficient c i : ℤ) : ℂ) := by
  change (Q).rhoU (originalNativeCartanEquiv n (originalNativeCompactCartanBasis n i)) = _
  rw [originalAdaptedGrading_rhoU_compact]
  have he : originalNativeCompactCartanCoordinates n (originalNativeCompactCartanBasis n i) =
      Pi.single i (1 : ℂ) := by
    change originalNativeCompactCartanCoordinates n
      ((originalNativeCompactCartanCoordinates n).symm ((Pi.basisFun ℂ (Fin n)) i)) = _
    rw [(originalNativeCompactCartanCoordinates n).apply_symm_apply]
    ext j
    simp
  rw [he]
  simp [Pi.single_apply, mul_ite, eq_comm]

end Adapted

/-- On the merged sign-content grading the actual half-sum has the
common unitary central translation prescribed by the coarse Levi. -/
theorem coarseContent_rhoU (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hc : signedContent μ ≠ 0) (v : Fin n → ℂ) :
    (coarseContentParabolic n μ hμ hc).rhoU
      ((originalNativeFullCartanCoordinates n).symm v) =
      ∑ i, (gradingSign (signContentGrading (signedContent μ) i) : ℂ) *
        ((n : ℂ) + 1 - (((contentLevelIndexSet (signContentGrading (signedContent μ)) 1).card : ℂ) +
          (contentLevelIndexSet (signContentGrading (signedContent μ)) (-1)).card + 1) / 2) * v i := by
  let s := signContentGrading (signedContent μ)
  change (originalAdaptedGradingParabolic n μ hμ s (signContentGrading_ne_zero _ hc)
    (originalCoarseContentGrading_adapted n μ hμ)).rhoU _ = _
  rw [originalAdaptedGrading_rhoU, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc]
  congr 1
  have h := congrArg (fun x : ℝ ↦ (x : ℂ))
    (coarse_radical_half_coefficient s (signContentGrading_values _) i)
  push_cast at h
  simpa only [Int.cast_add, Int.cast_sum] using h

/-- Native compact weight coordinates of the actual coarse half-sum. -/
theorem coarseContent_rhoU_coordinates (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hc : signedContent μ ≠ 0) (i : Fin n) :
    originalNativeCompactWeightCoordinates n
      ((coarseContentParabolic n μ hμ hc).rhoU.comp (originalNativeCartanEquiv n).toLinearMap) i =
      (gradingSign (signContentGrading (signedContent μ) i) : ℂ) *
        ((n : ℂ) + 1 - (((contentLevelIndexSet (signContentGrading (signedContent μ)) 1).card : ℂ) +
          (contentLevelIndexSet (signContentGrading (signedContent μ)) (-1)).card + 1) / 2) := by
  change originalNativeCompactWeightCoordinates n
    ((originalAdaptedGradingParabolic n μ hμ (signContentGrading (signedContent μ))
      (signContentGrading_ne_zero _ hc) (originalCoarseContentGrading_adapted n μ hμ)).rhoU.comp
        (originalNativeCartanEquiv n).toLinearMap) i = _
  rw [originalAdaptedGrading_rhoU_coordinates]
  have h := congrArg (fun x : ℝ ↦ (x : ℂ))
    (coarse_radical_half_coefficient (signContentGrading (signedContent μ))
      (signContentGrading_values _) i)
  push_cast at h
  simpa only [Int.cast_add, Int.cast_sum] using h

end ClassicalFPP.SectionFour
