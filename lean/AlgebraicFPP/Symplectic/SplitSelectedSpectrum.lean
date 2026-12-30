import AlgebraicFPP.Symplectic.SplitNestedSpectrum
import AlgebraicFPP.Symplectic.SplitInducingProjection
import ClassicalFPP.ExternalSymplecticParameters

/-! Restriction of the fine signed spectrum to the actual selected
zero factor of an exterior cut. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

namespace Retained
set_option maxRecDepth 4096


open RealFineSupport

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hm : Monotone F) (ho : ∀ x, F (-x) = -F x)
  (hc : F ∘ signedContent μ ≠ 0)
local notation "c" => F ∘ signedContent μ
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "Q" => contentTransformParabolic n μ hμ F hm ho hc
local notation "C" => contentTransformBottomLayerCartan n μ hμ F hm ho hc
local notation "α" => originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))
local notation "ωμ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "ax" => zeroContentProductAxes c
local notation "c₁" => c ∘ (ax).symm ∘ Sum.inl
local notation "c₂" => c ∘ (ax).symm ∘ Sum.inr
local notation "h₂" => zeroContentProductAxes_zero_grading c

variable {X : HC.{0} (splitSymplecticPresentation n).pair}
variable (V : ABPTV.CorrespondingLeviDatum
    (contentTransformBottomLayerCartan n μ hμ F hm ho hc) X
   
    (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))))
  (S : SelectedFactors μ hμ F hm ho hc V)
local notation "Y₀" => zeroGradeObject (c₂) (h₂) S.W S.W_harishChandra
local notation "ν" => retainedRow μ F
local notation "hν" => retainedRow_antitone μ F hμ
local notation "Y" => ABPTV.inCoordinates (splitSymplecticPresentation r) (Y₀)
local notation "D₀" => originalNativeCompactWeightData r
local notation "ων" => originalNativeCompactWeight r (fun i ↦ ((ν) i : ℂ))
local notation "a₀" => contentLevelIndex c 0

theorem selected_spectrum (hfix : ∀ x, F x ≠ 0 → F x = x) (hf : signedContent μ ≠ 0)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hl : (originalNativeCompactWeightData n).IsLowest
      (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (ht : (originalNativeCompactWeightData n).IsHighestWeight δ (ωμ))
    (h23 : ABPTV.Theorem23Statement (P))
    (δ₀ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hY : (Y).IsIrreducible)
    (hl₀ : (D₀).IsLowest (Y).coaction δ₀)
    (ht₀ : (D₀).IsHighestWeight δ₀ (ων))
    (h₂₃ : ABPTV.Theorem23Statement (originalSymplecticCartanPair r)) :
    (Finset.univ.filter fun i ↦ signedContent (ν) i ≠ 0).val.map
      (signedPair (signedContent (ν)) (restoredFineRow μ hμ X δ hX hl ht h23 ∘ (a₀))) =
    (Finset.univ.filter fun i ↦ signedContent (ν) i ≠ 0).val.map
      (signedPair (signedContent (ν)) (restoredFineRow (ν) (hν) (Y₀) δ₀ hY hl₀ ht₀ h₂₃)) := by
  by_cases hu : signedContent (ν) ≠ 0
  · let Z := (originalContentBottomLayerInput n μ hμ hf X δ hX hl ht).selectedLevi h23
    let J := (originalContentBottomLayerInput r (ν) (hν) hu (Y₀) δ₀ hY hl₀ ht₀).selectedLevi h₂₃
    obtain ⟨g,hg,hL⟩ := selected_projection μ hμ id monotone_id (fun _ ↦ rfl) F hm ho hf hc hu
      hfix Z V S δ hX hl ht δ₀ hY hl₀ ht₀ J
    unfold restoredFineRow
    rw [dif_pos hf,dif_pos hu]
    exact projected_spectrum μ hμ id monotone_id (fun _ ↦ rfl) F hm ho hf hc hu hfix
      Z.inducing Z.parameter Z.character J.inducing J.irreducible J.parameter J.character g hg hL
  simp [not_ne_iff.mp hu]

/-- The selected zero factor has real infinitesimal character and
both of the compact and signed profiles of the restricted parameter. -/
theorem selected_profiles (hfix : ∀ x, F x ≠ 0 → F x = x)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hl : (originalNativeCompactWeightData n).IsLowest
      (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (ht : (originalNativeCompactWeightData n).IsHighestWeight δ (ωμ))
    (h23 : ABPTV.Theorem23Statement (P))
    (d : RealFineSupport) (hd : RealFineAt μ hμ X δ hX hl ht h23 d)
    (δ₀ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hY : (Y).IsIrreducible)
    (hl₀ : (D₀).IsLowest (Y).coaction δ₀)
    (ht₀ : (D₀).IsHighestWeight δ₀ (ων))
    (h₂₃ : ABPTV.Theorem23Statement (originalSymplecticCartanPair r)) :
    (∃ Λ : Module.Dual ℂ (originalNativeFullCartan r),
      HasInfinitesimalCharacter (Y₀).obj.lieAction
        ((originalLowestPositiveCartan r (ν) (hν)).centralCharacter Λ) ∧
      ∀ i, ((originalNativeFullWeightBasis r).repr Λ i).im = 0) ∧
    (d.restrict F).compact = Finset.univ.val.map (signedContent (ν)) ∧
    (d.restrict F).signedBlocks =
      (Finset.univ.filter fun i ↦ signedContent (ν) i ≠ 0).val.map
        (signedPair (signedContent (ν)) (restoredFineRow (ν) (hν) (Y₀) δ₀ hY hl₀ ht₀ h₂₃)) := by
  have hf : signedContent μ ≠ 0 := by
    intro he
    apply hc
    funext i
    have hh := ho 0
    rw [neg_zero] at hh
    simp only [Function.comp_apply, he, Pi.zero_apply]
    linarith
  obtain ⟨Λ,hΛ,hr⟩ := hd.1
  let Z := (originalContentBottomLayerInput n μ hμ hf X δ hX hl ht).selectedLevi h23
  have hreal := selected_real_character μ hμ F hm ho hc V S hf (ν) (hν)
    (retainedRow_site μ F hμ hm) δ hX hl ht Z Λ hΛ hr
  obtain ⟨hcomp,hsg⟩ := d.restrict_retained F (restoredFineRow μ hμ X δ hX hl ht h23)
    μ hμ hm ho hd.2.1 hd.2.2.1
  exact ⟨⟨_,hreal⟩,hcomp,hsg.trans (selected_spectrum μ hμ F hm ho hc V S hfix hf
    δ hX hl ht h23 δ₀ hY hl₀ ht₀ h₂₃)⟩

end Retained

end ClassicalFPP.SectionFour
