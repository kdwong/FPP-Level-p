import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.TwistedOccurrence
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourLemma42Theorem
import ClassicalFPP.SectionFourPairFormScaling

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 340000
set_option diagnostics true
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

section General

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {C : BottomLayerCartan D Q}
  {X : HC.{u} ρP.pair} (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)

local notation "Z" => I.selectedLevi h23

/-- Ambient first-level positivity determines one real normalization
on all dominant lowest isotypic spaces of the selected Levi module. -/
theorem selectedLevi_lowest_isotypics_positive_scale
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel ρP D X, v ≠ 0 → 0 < (H.toForm v v).re)
    (b : (Z).LeviForm) (hb : b.toForm.Nondegenerate) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ (τ : LeviCompactType B) (η : C.Weight),
      C.IsLeviLowest (Z).inducing τ η → C.compactDominant (η + C.noncompactShift) →
      ∀ v ∈ τ.isotypic (Z).inducing.coaction, v ≠ 0 →
        0 < (((r : ℂ) • b.toForm) v v).re := by
  obtain ⟨r, hr, comparison⟩ := I.selectedLevi_signatures h23 H b hH hb
  refine ⟨r, hr, ?_⟩
  intro τ η hlow hdom v hv hne
  obtain ⟨σ, hσ, hσlow, _⟩ := (Z).lowest_correspondence τ η hlow
  have hw : I.weight + (η - (Z).lowestWeight) = η + C.noncompactShift := by
    exact (congrArg (fun ξ : C.Weight ↦ ξ + (η - (Z).lowestWeight))
      (Z).weight_shift).trans (by abel)
  have hweight : C.IsLeviHighestWeight τ ((Z).lowestWeight + (η - (Z).lowestWeight)) := by
    exact Eq.mpr (congrArg (C.IsLeviHighestWeight τ)
      (show (Z).lowestWeight + (η - (Z).lowestWeight) = η by abel)) hlow.2.1
  obtain ⟨e, _⟩ := (comparison τ (η - (Z).lowestWeight) hlow.1 hweight
    (Eq.mpr (congrArg C.compactDominant hw) hdom)).2 σ
      (Eq.mpr (congrArg (D.IsHighestWeight σ) hw) hσ)
  apply bottomLayerFormEmbedding_positive_scale e ?_ ⟨v, hv⟩
    (fun hz ↦ hne (congrArg Subtype.val hz))
  intro w hwne
  exact hpos w (ABPTV.isotypic_le_firstLevel ρP X D hσlow (Or.inl rfl) w.property)
    (fun hz ↦ hwne (Subtype.ext hz))

end General

private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_sp
private local instance (m : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification

variable {n : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)

  (X : HC.{0} (splitSymplecticPresentation (n + 1)).pair)
  (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1))) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).IsIrreducible)
  (hlowδ : (originalNativeCompactWeightData (n + 1)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).coaction δ)
  (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
    (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (n + 1)))

set_option backward.isDefEq.respectTransparency.types true

local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "C" => originalContentBottomLayerCartan (n + 1) μ hμ hc
local notation "Q" => originalContentParabolic (n + 1) μ hμ hc
local notation "I" => originalContentBottomLayerInput (n + 1) μ hμ hc X δ hX hlowδ hδ
local notation "Z" => (I).selectedLevi h23
local notation "χ" => originalCommonDeterminantCharacter (n + 1) μ
local notation "κ" => originalCommonDeterminantWeight (n + 1) μ hμ hc (C)
local notation "T" => pairCharacterTwist χ (Z).inducing
local notation "Bfull" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (n + 1) (signedContent μ)
local notation "ζ" => originalContentTwistedWeight (n + 1) μ hμ hc (C)
local notation "ω" => originalNativeCompactWeight (n + 1)

/-- The same common normalization applies after the actual determinant
twist, including every permitted reversed lowest type. -/
theorem original_twisted_lowest_isotypics_positive_scale
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (D) X, v ≠ 0 → 0 < (H.toForm v v).re)
    (b : (T).InvariantHermitianForm ((Q).leviPairConjugation (C).realAdjoint))
    (hb : b.toForm.Nondegenerate) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ (ν : Fin (n + 1) → ℤ), Antitone ν →
      ∀ τ : LeviCompactType (Bfull), (C).IsLeviLowest (T) τ (ζ ν) →
      ∀ v ∈ τ.isotypic (T).coaction, v ≠ 0 → 0 < (((r : ℂ) • b.toForm) v v).re := by
  let b₀ : (Z).LeviForm := pairCharacterUntwistForm χ ((Q).leviPairConjugation (C).realAdjoint)
    (originalCommonDeterminant_unitary (n + 1) μ hμ hc (C).realAdjoint) (Z).inducing b
  have hb₀ : b₀.toForm.Nondegenerate := hb
  let normalization := selectedLevi_lowest_isotypics_positive_scale
    (P := originalSymplecticCartanPair (n + 1)) (ρP := splitSymplecticPresentation (n + 1))
    («D» := (D)) («Q» := (Q)) («C» := (C)) (X := X)
  let hp₀ := normalization (I) h23 H hH hpos b₀ hb₀
  obtain ⟨r, hr, hp⟩ := hp₀
  refine ⟨r, hr, ?_⟩
  intro ν hν τ hlow v hv hne
  let wν : (C).Weight := ω (fun i ↦ (ν i : ℂ))
  let σ := characterTwistLeviType (χ).value⁻¹ τ
  have hcancel : characterTwistLeviType (χ).value σ = τ :=
    characterTwistLeviType_cancel (χ).value τ
  have hlow' := Eq.mp (congrArg (fun η : (C).Weight ↦ (C).IsLeviLowest (T) τ η)
    (originalContentTwistedWeight_selected (n + 1) μ hμ hc (C) (Z) rfl ν)) hlow
  have hlowσ := original_commonTwist_lowest_untwist (n + 1) μ hμ hc (C)
    (Z).inducing (Z).irreducible σ ((Z).lowestWeight + (wν - (I).weight))
    (Eq.mpr (congrArg (fun θ : LeviCompactType (Bfull) ↦
      (C).IsLeviLowest (T) θ (((Z).lowestWeight + (wν - (I).weight)) + κ))
      hcancel) hlow')
  have hw : ((Z).lowestWeight + (wν - (I).weight)) + (C).noncompactShift = wν :=
    (add_right_comm _ _ _).trans
      ((congrArg (fun ξ : (C).Weight ↦ ξ + (wν - (I).weight))
        (Z).weight_shift.symm).trans (by abel))
  have hvσ : v ∈ σ.isotypic (Z).inducing.coaction := by
    have hv' := Eq.mpr (congrArg (fun θ : LeviCompactType (Bfull) ↦
      v ∈ θ.isotypic (T).coaction) hcancel) hv
    exact Eq.mp (congrArg (fun S : Submodule ℂ (Z).inducing.V ↦ v ∈ S)
      (pairTwistLeviType_isotypic (χ) σ (Z).inducing)) hv'
  have hdom : (C).compactDominant wν :=
    originalCompactDominant_of_antitone (n + 1) μ hμ hc (C) ν hν
  exact hp σ _ hlowσ (Eq.mpr (congrArg (C).compactDominant hw) hdom) v hvσ hne

end ClassicalFPP.SectionFour
