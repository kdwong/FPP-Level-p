import ClassicalFPP.SectionFourContentStagesRelativeSelection

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (F : ℝ → ℝ) (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)

local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "Wgt" => Module.Dual ℂ (D).h
local notation "Q₁" => originalContentParabolic n μ hμ hc
local notation "Q₂" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "C₁" => originalContentBottomLayerCartan n μ hμ hc
local notation "C₂" => contentTransformBottomLayerCartan n μ hμ F hmono hodd hs
local notation "N" => contentTransformNestedData n μ hμ hc F hmono hodd hs
local notation "ωμ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "α" => originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))
local notation "α₁" => @Sub.sub (Wgt) inferInstance (α) ((Q₁).rhoU.comp (C₁).includeCompact)
local notation "α₂" => @Sub.sub (Wgt) inferInstance (α) ((Q₂).rhoU.comp (C₂).includeCompact)

/-- In the fine packet the relative subquotient relation singles out
exactly one isomorphism class. -/
theorem contentTransform_selected_outer_relative_inducing
    {X : HC.{0} (splitSymplecticPresentation n).pair}
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible) (hδ : (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hweight : (D).IsHighestWeight δ (ωμ))
    (Z₂ : ABPTV.CorrespondingLeviDatum (C₂) X
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))
      (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ)))) :
    ∃ Z₁ : Representations.{0} (Q₁).leviPair,
      InLeviAdmissiblePacket (C₁) ((α₂) - relativeCartanRho (N) (C₁)) Z₁ ∧
        RelativePacketSubquotient (N) (C₂) (α₂) Z₁ Z₂.inducing ∧
        ∀ Z₁' : Representations.{0} (Q₁).leviPair,
          InLeviAdmissiblePacket (C₁) ((α₂) - relativeCartanRho (N) (C₁)) Z₁' →
          RelativePacketSubquotient (N) (C₂) (α₂) Z₁' Z₂.inducing → Nonempty (Z₁ ≅ Z₁') := by
  have hparam : @Sub.sub (Wgt) inferInstance (α₂) (relativeCartanRho (N) (C₁)) = (α₁) := by
    apply LinearMap.ext
    intro T
    have hρ := LinearMap.congr_fun
      (contentStages_relativeCartanRho n μ hμ hc F hmono hodd hs) T
    change (α) T - (Q₂).rhoU ((C₂).includeCompact T) - relativeCartanRho (N) (C₁) T =
      (α) T - (Q₁).rhoU ((C₁).includeCompact T)
    change relativeCartanRho (N) (C₁) T = (Q₁).rhoU ((C₁).includeCompact T) -
      (Q₂).rhoU ((C₂).includeCompact T) at hρ
    rw [hρ]
    ring
  let I := originalContentBottomLayerInput n μ hμ hc X δ hX hδ hweight
  let Z₁ := I.selectedLevi (ABPTV.theorem23 (P))
  have h₁ : InLeviAdmissiblePacket (C₁) (α₁) Z₁.inducing := correspondingLeviDatum_mem_packet Z₁
  refine ⟨Z₁.inducing, ?_, contentTransform_selected_relative_compatibility
    n μ hμ hc F hmono hodd hs δ hX hδ hweight Z₁ Z₂, ?_⟩
  · exact Eq.mpr (congrArg (fun ζ : Wgt ↦ InLeviAdmissiblePacket (C₁) ζ Z₁.inducing) hparam) h₁
  intro W hW hsW
  exact selectedFine_iso_relative_inducing (N) δ hX hδ hweight I.projection I.contains
    (contentTransformBottomCartan_contains n μ hμ F hmono hodd hs) Z₁ Z₂ W
    (Eq.mp (congrArg (fun ζ : Wgt ↦ InLeviAdmissiblePacket (C₁) ζ W) hparam) hW) hsW

end ClassicalFPP.SectionFour
