import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCentralLowestFineConstituent
import ClassicalFPP.SectionFourCentralDiscreteCoefficient

/-! The actual discrete inducing representation attached to the fine
constituent in the selected compact Levi lowest type. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "C" => centralOriginalCommonCartanPair s hs μ hlen hform
local notation "I" => centralOriginalInductionGeometry s hs hpos μ hμ hlen hform
local notation "K" => centralOriginalHalfRootData s hs hpos μ hμ hlen hform
local notation "P" => originalSymplecticCartanPair n

private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan
private local instance : (I).leviPair.Presentation := (I).leviPresentation

private theorem retain_discrete_predicate {T : Type*} {A B E : T → Prop}
    (h : ∃ t, A t ∧ B t) (k : ∀ t, A t → E t) : ∃ t, A t ∧ B t ∧ E t := by
  obtain ⟨t,ha,hb⟩ := h
  exact ⟨t,ha,hb,k t ha⟩

/-- The same selected Levi lowest type supplies an actual fine representation
and its irreducible ordinary-Levi discrete coefficient. -/
theorem centralOriginalSelectedLevi_exists_discrete_coefficient
    (h42 : (K).Proposition42ForwardStatement)
    (h23 : ABPTV.Theorem23Statement (P))
    (X : HC.{0} (splitSymplecticPresentation n).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hlow : (originalNativeCompactWeightData n).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (hweight : (originalNativeCompactWeightData n).IsHighestWeight δ
      (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))) :
    let Z := (originalContentBottomLayerInput n μ hμ
      (central_signedContent_ne_zero s hpos μ hlen hform)
      X δ hX hlow hweight).selectedLevi h23
    ∃ γ : Representations (C),
      OrdinaryInduction.IsFineAt γ ((G).lambda - (G).rhoU) ∧
      (∃ f : γ.V →ₗ[ℂ] (Fin Z.lowestType.dim → ℂ), f ≠ 0 ∧
        γ.Intertwines
          (centralOriginalLowestFineGKModule s hs hpos μ hμ hlen hform Z.lowestType) f) ∧
      (centralOriginalDiscreteCoefficient s hs hpos μ hμ hlen hform γ).IsHarishChandra ∧
      (centralOriginalDiscreteCoefficient s hs hpos μ hμ hlen hform γ).IsIrreducible ∧
      (∀ (H : (G).splitSpace)
        (v : (centralOriginalDiscreteCoefficient s hs hpos μ hμ hlen hform γ).V),
        (centralOriginalDiscreteCoefficient s hs hpos μ hμ hlen hform γ).action
          (LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi H.val) v = 0) :=
  retain_discrete_predicate
    (centralOriginalSelectedLevi_exists_fine_constituent
      s hs hpos μ hμ hlen hform h42 h23 X δ hX hlow hweight)
    (centralOriginalDiscreteCoefficient_properties
      s hs hpos μ hμ hlen hform h42 δ hweight)

end ClassicalFPP.SectionFour
