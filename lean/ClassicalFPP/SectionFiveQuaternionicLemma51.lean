import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCTheorem23
import ClassicalFPP.SelectedRelativeIrreducible
import ClassicalFPP.SectionFiveQuaternionicLemma51Positive

noncomputable section
open Langlands.HarishChandra
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "D" => originalQuaternionicCompactWeightData p q
local notation "B" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
private local instance : CommRing B := inferInstance
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- The selected Hermitian form and directional transfer at two fixed ranks. -/
private def Lemma51At (p q : ℕ) : Prop :=
  ∀ (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
    (i₀ : Fin p ⊕ Fin q) (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra p q))
    (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible)
    (hlow : (originalQuaternionicCompactWeightData p q).IsLowest
      (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction δ)
    (hδ : (originalQuaternionicCompactWeightData p q).IsHighestWeight δ
      (originalQuaternionicRowWeight p q α β))
    (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation p q) X),
    H.Nondegenerate →
    let h23 := ABPTV.theorem23 (originalQuaternionicSymplecticCartanPair p q)
    ∃ K : (quaternionicSelectedTwistedSiegelModule α β hα hβ i₀ X δ hX hlow hδ h23).InvariantHermitianForm
      (quaternionicSiegelUnitaryConjugation p q α β hα hβ i₀),
      K.toForm.Nondegenerate ∧ QuaternionicLemma51Transfer α β hα hβ i₀ X δ hX hlow hδ h23 H K

private theorem lemma51At_succ (p q : ℕ) : Lemma51At (p + 1) (q + 1) :=
  fun α β hα hβ i₀ X δ hX hlow hδ H hH ↦
    (original_lemma51_positive_ranks α β hα hβ i₀ X δ hX hlow hδ H hH).2

private theorem positive_indices {A : ℕ → ℕ → Prop}
    (hs : ∀ p q, A (p + 1) (q + 1)) {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) : A p q := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  exact hs r s

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
  (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
  (δ : CompactType (quaternionicCompactProductCoordinateAlgebra p q))
  (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible)
  (hlow : (originalQuaternionicCompactWeightData p q).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction δ)
  (hδ : (originalQuaternionicCompactWeightData p q).IsHighestWeight δ
    (originalQuaternionicRowWeight p q α β))
local notation "h23" => ABPTV.theorem23 (originalQuaternionicSymplecticCartanPair p q)
local notation "C" => quaternionicSiegelBottomLayerCartan α β hα hβ i₀
local notation "I" => quaternionicSiegelBottomLayerInput α β hα hβ i₀ X δ hX hlow hδ
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀
local notation "Z" => (I).selectedLevi h23
local notation "χ" => (Q).determinantPairCharacter
local notation "κ" => parabolicCharacterWeight (C) (χ)
local notation "T" => pairCharacterTwist (χ) (Z).inducing
local notation "Y" => quaternionicSelectedTwistedSiegelModule α β hα hβ i₀ X δ hX hlow hδ h23
local notation "Γ" => quaternionicSiegelUnitaryConjugation p q α β hα hβ i₀

/-- Lemma 5.1 for the actual selected representation, including an empty row. -/
theorem original_lemma51 (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation p q) X) (hH : H.Nondegenerate) :
    (∀ value ∈ sites α β, 1 / 2 ≤ content (sites α β) value) ∧
    ∃ K : (Y).InvariantHermitianForm Γ, K.toForm.Nondegenerate ∧
      QuaternionicLemma51Transfer α β hα hβ i₀ X δ hX hlow hδ h23 H K := by
  refine ⟨fun _ hB ↦ content_ge_half hα hβ hB, ?_⟩
  by_cases hempty : p = 0 ∨ q = 0
  · let hf := (ABPTV.BottomLayerInput.selectedLevi_hermiticity (I) h23).mp ⟨H, hH⟩
    let form := hf.choose
    let hK := exists_quaternionicSelectedTwistedSiegel_form α β hα hβ i₀ X δ hX hlow hδ h23 form
    let K := hK.choose
    exact ⟨K, hK.choose_spec.symm ▸ hf.choose_spec,
      quaternionicLemma51Transfer_of_empty_row α β hα hβ i₀ X δ hX hlow hδ h23 hempty H K⟩
  · have hp : p ≠ 0 := fun hz ↦ hempty (Or.inl hz)
    have hq : q ≠ 0 := fun hz ↦ hempty (Or.inr hz)
    have hpos : Lemma51At p q := positive_indices lemma51At_succ hp hq
    exact hpos α β hα hβ i₀ X δ hX hlow hδ H hH

/-- The auxiliary Cartan axis is constructed. In total rank zero both rows
are empty, so there is no directional witness or parallelogram reversal. -/
theorem original_lemma51_all_ranks (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation p q) X) (hH : H.Nondegenerate) :
    (∀ value ∈ sites α β, 1 / 2 ≤ content (sites α β) value) ∧
    (p + q = 0 ∨ ∃ j₀ : Fin p ⊕ Fin q,
      (quaternionicSiegelBottomLayerCartan α β hα hβ j₀).IsLambdaA
        (originalQuaternionicRowWeight p q α β) (originalQuaternionicContentWeight p q α β) ∧
      ∃ K : (quaternionicSelectedTwistedSiegelModule α β hα hβ j₀ X δ hX hlow hδ h23).InvariantHermitianForm
        (quaternionicSiegelUnitaryConjugation p q α β hα hβ j₀),
        K.toForm.Nondegenerate ∧
          QuaternionicLemma51Transfer α β hα hβ j₀ X δ hX hlow hδ h23 H K) := by
  refine ⟨fun _ hB ↦ content_ge_half hα hβ hB, ?_⟩
  by_cases hzero : p + q = 0
  · exact Or.inl hzero
  · apply Or.inr
    have haxis : Nonempty (Fin p ⊕ Fin q) := by
      by_cases hp : 0 < p
      · exact ⟨Sum.inl ⟨0, hp⟩⟩
      · exact ⟨Sum.inr ⟨0, by omega⟩⟩
    let j₀ := Classical.choice haxis
    exact ⟨j₀, quaternionicSiegelBottomCartan_isLambdaA α β hα hβ j₀,
      (original_lemma51 α β hα hβ j₀ X δ hX hlow hδ H hH).2⟩

end ClassicalFPP.SectionFive
