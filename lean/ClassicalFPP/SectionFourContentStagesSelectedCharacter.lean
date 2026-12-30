import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourContentStagesSelectedCompatibility
import ClassicalFPP.SectionFourContentStagesNormalizedCharacter

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]

private theorem leviCharacter_of_subquotient
    (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] {X Y : Representations.{u} Q.leviPair}
    (lam : Module.Dual ℂ Q.C.h) (hY : Q.HasLeviInfinitesimalCharacter Y lam)
    (hsub : Representations.IsSubquotient X Y) : Q.HasLeviInfinitesimalCharacter X lam := by
  obtain ⟨p, hp, hχ⟩ := hY
  obtain ⟨M, i, q, hi, hq⟩ := hsub
  refine ⟨p, hp, ?_⟩
  have hiU (a : UniversalEnvelopingAlgebra ℂ Q.l) (v : M.V) :
      Representations.linearMap i ((UniversalEnvelopingAlgebra.lift ℂ M.action) a v) =
        (UniversalEnvelopingAlgebra.lift ℂ Y.action) a (Representations.linearMap i v) := by
    letI := M.envelopingModule
    letI := Y.envelopingModule
    exact (Representations.envelopingLinearMap (Representations.morphism_intertwines i)).map_smul a v
  have hM := hχ.of_injective (Representations.linearMap i) hi hiU
  refine hM.of_surjective (Representations.linearMap q) hq (fun a v ↦ ?_)
  letI := M.envelopingModule
  letI := X.envelopingModule
  exact (Representations.envelopingLinearMap (Representations.morphism_intertwines q)).map_smul a v

private theorem leviCharacter_parameter_eq
    (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation] (X : Representations.{u} Q.leviPair)
    (lam nu : Module.Dual ℂ Q.C.h) (he : lam = nu)
    (hX : Q.HasLeviInfinitesimalCharacter X lam) : Q.HasLeviInfinitesimalCharacter X nu :=
  he ▸ hX

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (F : ℝ → ℝ) (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)

local notation "P₀" => originalSymplecticCartanPair n
local notation "D₀" => originalNativeCompactWeightData n
local notation "Q₁" => originalContentParabolic n μ hμ hc
local notation "Q₂" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "C₁" => originalContentBottomLayerCartan n μ hμ hc
local notation "C₂" => contentTransformBottomLayerCartan n μ hμ F hmono hodd hs
local notation "N" => contentTransformNestedData n μ hμ hc F hmono hodd hs
local notation "ωμ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "α" => originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))
local notation "Wgt" => Module.Dual ℂ (originalNativeFullCartan n)

/-- The actual relative determinant has twice the actual relative
nilradical half-sum on the common full Cartan. -/
theorem contentStagesDeterminantCartanShift_eq_relativeRho :
    contentStagesDeterminantCartanShift n μ hμ hc F hmono hodd hs =
      2 • contentStagesRelativeFullRho n μ hμ hc F hmono hodd hs := by
  have hsec (H : originalNativeFullCartan n) :
      nestedRelativeFineSection (N) (LieSubalgebra.inclusion (Q₁).cartan_le_levi H) =
        contentStagesFullCartanSection n (signedContent μ) F hodd H := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  ext H
  change (N).relative.determinant.differential
      (nestedRelativeFineSection (N) (LieSubalgebra.inclusion (Q₁).cartan_le_levi H)) = _
  rw [hsec]
  exact LinearMap.congr_fun
    (contentStages_relativeDeterminant_fullCartan n μ hμ hc F hmono hodd hs) H

/-- All full-Cartan normalizations combine to the genuine relative
half-sum shift. No equality of parameters is assumed. -/
theorem contentStagesNormalizedParameter_eq_relativeShift (lam : Wgt) :
    contentStagesNormalizedParameter n μ hμ hc F hmono hodd hs lam =
      lam + contentStagesRelativeFullRho n μ hμ hc F hmono hodd hs := by
  let u₁ : Wgt := (Q₁).rhoU
  let u₂ : Wgt := (Q₂).rhoU
  let l₁ : Wgt := (Q₁).rhoL
  let l₂ : Wgt := (Q₂).rhoL
  have hρ : l₁ + u₁ = l₂ + u₂ := by
    calc
      l₁ + u₁ = (Q₁).C.rho := (Q₁).rho_eq_rhoL_add_rhoU.symm
      _ = (Q₂).C.rho := rfl
      _ = l₂ + u₂ := (Q₂).rho_eq_rhoL_add_rhoU
  have hl : l₁ = l₂ + u₂ - u₁ := eq_sub_iff_add_eq.mpr hρ
  change (lam + contentStagesDeterminantCartanShift n μ hμ hc F hmono hodd hs + l₁) - l₂ = _
  rw [contentStagesDeterminantCartanShift_eq_relativeRho n μ hμ hc F hmono hodd hs,
    contentStages_relativeFullRho n μ hμ hc F hmono hodd hs]
  change (lam + 2 • (u₁ - u₂) + l₁) - l₂ = lam + (u₁ - u₂)
  rw [hl, two_smul]
  abel

/-- The actual selected transformed Levi representation inherits the
full normalized relative character of the originally selected fine
representation. Selection is proved through the packet stages diagram;
the character is then inherited along the actual subquotient maps. -/
theorem contentTransform_selected_character_stages
    {X : HC.{0} (splitSymplecticPresentation n).pair}
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible) (hδ : (D₀).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hweight : (D₀).IsHighestWeight δ (ωμ))
    (Z₁ : ABPTV.CorrespondingLeviDatum (C₁) X (ωμ) (α))
    (Z₂ : ABPTV.CorrespondingLeviDatum (C₂) X (ωμ) (α)) :
    (Q₂).HasLeviInfinitesimalCharacter Z₂.inducing
      (contentStagesNormalizedParameter n μ hμ hc F hmono hodd hs Z₁.parameter) := by
  have hsub := contentTransform_selected_relative_compatibility
    n μ hμ hc F hmono hodd hs δ hX hδ hweight Z₁ Z₂
  exact leviCharacter_of_subquotient (Q₂) _
    (contentStages_rightInduction_hasLeviInfinitesimalCharacter
      n μ hμ hc F hmono hodd hs Z₁.inducing Z₁.parameter Z₁.character (N).relative.degree) hsub.1

/-- The actual selected outer constituent has full Levi infinitesimal
character at the selected fine parameter plus the actual relative half-sum. -/
theorem contentTransform_selected_character_shift
    {X : HC.{0} (splitSymplecticPresentation n).pair}
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible) (hδ : (D₀).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hweight : (D₀).IsHighestWeight δ (ωμ))
    (Z₁ : ABPTV.CorrespondingLeviDatum (C₁) X (ωμ) (α))
    (Z₂ : ABPTV.CorrespondingLeviDatum (C₂) X (ωμ) (α)) :
    (Q₂).HasLeviInfinitesimalCharacter Z₂.inducing
      (@Add.add (Wgt) inferInstance Z₁.parameter
        (contentStagesRelativeFullRho n μ hμ hc F hmono hodd hs)) := by
  exact leviCharacter_parameter_eq (Q₂) Z₂.inducing _ _
    (contentStagesNormalizedParameter_eq_relativeShift n μ hμ hc F hmono hodd hs Z₁.parameter)
    (contentTransform_selected_character_stages n μ hμ hc F hmono hodd hs
      δ hX hδ hweight Z₁ Z₂)

/-- The same full ambient parameter determines the actual selected fine
and transformed Levi characters, with the respective nilradical shifts. -/
theorem contentTransform_selected_character_common_ambient
    {X : HC.{0} (splitSymplecticPresentation n).pair}
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible) (hδ : (D₀).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hweight : (D₀).IsHighestWeight δ (ωμ))
    (Z₁ : ABPTV.CorrespondingLeviDatum (C₁) X (ωμ) (α))
    (Z₂ : ABPTV.CorrespondingLeviDatum (C₂) X (ωμ) (α)) :
    (Q₂).HasLeviInfinitesimalCharacter Z₂.inducing
      (@Sub.sub (Wgt) inferInstance
        (@Add.add (Wgt) inferInstance Z₁.parameter (Q₁).rhoU) (Q₂).rhoU) := by
  have h := contentTransform_selected_character_shift n μ hμ hc F hmono hodd hs
    δ hX hδ hweight Z₁ Z₂
  have hp : @Add.add (Wgt) inferInstance Z₁.parameter
      (contentStagesRelativeFullRho n μ hμ hc F hmono hodd hs) =
        @Sub.sub (Wgt) inferInstance
          (@Add.add (Wgt) inferInstance Z₁.parameter (Q₁).rhoU) (Q₂).rhoU := by
    rw [contentStages_relativeFullRho n μ hμ hc F hmono hodd hs]
    exact (add_sub_assoc (Z₁.parameter : Wgt) (Q₁).rhoU (Q₂).rhoU).symm
  exact leviCharacter_parameter_eq (Q₂) Z₂.inducing _ _ hp h

end ClassicalFPP.SectionFour
