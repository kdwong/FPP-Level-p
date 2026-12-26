import ClassicalFPP.SectionFiveQuaternionicResidualCentralizer
import ClassicalFPP.SectionFiveQuaternionicResidualCartanTangent
import ClassicalFPP.SectionFiveQuaternionicContentCartanProjection
import ClassicalFPP.SectionFiveQuaternionicOriginalRealAdjoint
import ClassicalFPP.SectionFiveQuaternionicInvariantForm
import ClassicalFPP.SectionFiveQuaternionicParameterDominance

/-! The actual bottom-layer Cartan and zero residual determinant weight. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
attribute [local instance] LieRing.ofAssociativeRing

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "D" => originalQuaternionicCompactWeightData p q
local notation "E" => originalQuaternionicCartanEquiv p q

private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] g₀) := isKilling_complexification
private local instance : IsKilling ℂ (P).k := originalQuaternionicCompact_isKilling p q

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i : Fin p ⊕ Fin q) (hi : 2 * zeroLength α + 1 < Sum.elim (site α) (site β) i)
local notation "Q" => quaternionicResidualProperParabolic α β hα hβ i hi

/-- The bottom-layer Cartan of the actual cutoff parabolic. All rational
point-separation and connectedness assertions are proved for its original
compact centralizer. -/
def quaternionicResidualBottomLayerCartan : BottomLayerCartan (D) (Q) where
  ambientPoints := quaternionicCompactProductAlgebraicPointsSeparate p q
  leviPoints := quaternionicResidualCompactLeviCoordinate_points α β
  ambientConnected := quaternionicCompactProductCoordinate_connected p q
  leviConnected := quaternionicResidualCompactLeviCoordinate_connected α β
  realAdjoint := originalQuaternionicSymplecticCartanPair_real p q
  includeCompact := (E).toLinearMap
  include_eq := originalQuaternionicCartanEquiv_include p q
  projectCompact := (E).symm.toLinearMap
  project_eq := originalQuaternionicCartanEquiv_project_eq p q
  tangent := quaternionicResidualCartanTangent α β hα hβ i hi
  tangent_eq := quaternionicResidualCartanTangent_eq α β hα hβ i hi
  compactGrading := (E).symm (Q).grading
  grading_eq := (E).apply_symm_apply _
  positiveElement := (E).symm (Q).C.positiveElement
  regular γ _ := by
    change (γ.1 ((E) ((E).symm (Q).C.positiveElement))).re ≠ 0
    rw [(E).apply_symm_apply]
    exact (Q).C.regular γ
  positive_full γ _ := by
    change (Q).C.rootBase.IsPos γ ↔
      0 < (γ.1 ((E) ((E).symm (Q).C.positiveElement))).re
    rw [(E).apply_symm_apply]
    exact (Q).C.rootBase_isPos_iff γ
  positive_compact γ := by
    have hp (η : (D).h.root) (hη : 0 < (η.1 (D).positiveElement).re) :
        0 < (η.1 ((E).symm (Q).C.positiveElement)).re :=
      quaternionicResidualCompatiblePositiveCartan_compact_positive α β hα hβ η hη
    refine ⟨?_, hp γ⟩
    intro hV
    by_contra hstd
    have hn : (γ.1 (D).positiveElement).re < 0 :=
      lt_of_le_of_ne (le_of_not_gt hstd) (originalQuaternionicStandardPositiveElement_regular p q γ)
    let η : (D).h.root := (IsKilling.rootSystem (D).h).reflectionPerm γ γ
    have hη : (η.1 : Module.Dual ℂ (D).h) = -γ.1 :=
      (IsKilling.rootSystem (D).h).root_eq_neg_iff.mpr rfl
    have hs : 0 < (η.1 (D).positiveElement).re := by
      change 0 < ((η.1 : Module.Dual ℂ (D).h) (D).positiveElement).re
      rw [hη, LinearMap.neg_apply, Complex.neg_re]
      exact neg_pos.mpr hn
    have hv := hp η hs
    change 0 < ((η.1 : Module.Dual ℂ (D).h) ((E).symm (Q).C.positiveElement)).re at hv
    rw [hη, LinearMap.neg_apply, Complex.neg_re] at hv
    exact (not_lt_of_ge hV.le) (neg_pos.mp hv)
  form := originalQuaternionicFullInvariantForm p q i
  form_agrees μ ν hμ _ := by
    change originalQuaternionicCompactCoordinateForm p q μ ν =
      ((originalQuaternionicFullInvariantForm p q i).form
        (μ.comp (E).symm.toLinearMap) (ν.comp (E).symm.toLinearMap)).re
    exact originalQuaternionicFullInvariantForm_agrees p q i μ ν hμ

/-- The actual residual determinant weight vanishes on every original
retained Cartan direction. No bottom-layer Cartan is supplied as a hypothesis. -/
theorem quaternionicResidualBottomLayerCartan_shift_zero
    {T : (D).h} (hT : T ∈ quaternionicResidualCartanSpan α β) :
    (quaternionicResidualBottomLayerCartan α β hα hβ i hi).noncompactShift T = 0 := by
  let C := quaternionicResidualBottomLayerCartan α β hα hβ i hi
  let a := quaternionicResidualRealGradingCoordinates α β
  let A := originalQuaternionicCompactCartanCoordinates p q
  have hc : A C.compactGrading =
      (fun j : Fin p ↦ (a (.inl j) : ℂ), fun j : Fin q ↦ (a (.inr j) : ℂ)) := by
    change (LinearEquiv.prodCongr minusculeCartanEquiv minusculeCartanEquiv)
      (originalQuaternionicCompactCartanEquiv p q
        ((E).symm (quaternionicFullCartanParameter ε hε a))) = _
    rw [originalQuaternionicCompactParameter_factors]
    exact Prod.ext (symplecticDiagonalParameter_coordinates _) (symplecticDiagonalParameter_coordinates _)
  apply quaternionic_original_residual_shift_zero C α β ?_ hT
  rw [hc]
  funext j
  cases j with
  | inl j => exact congrFun (quaternionicResidualRealGradingCoordinates_complex α β) (.inl j)
  | inr j => exact congrFun (quaternionicResidualRealGradingCoordinates_complex α β) (.inr j)

end ClassicalFPP.SectionFive
