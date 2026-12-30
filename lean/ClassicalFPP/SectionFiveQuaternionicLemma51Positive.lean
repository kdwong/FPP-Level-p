import AlgebraicFPP.Symplectic.QuaternionicLemma51Form
import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCTheorem23
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SelectedRelativeIrreducible
import ClassicalFPP.SectionFiveQuaternionicLemma51Transfer

noncomputable section
open Langlands.HarishChandra
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin (p + 1)) (Fin (q + 1))
local notation "hε" => signaturePlaneSign_square (Fin (p + 1)) (Fin (q + 1))
local notation "P" => originalQuaternionicSymplecticCartanPair (p + 1) (q + 1)
local notation "D" => originalQuaternionicCompactWeightData (p + 1) (q + 1)
local notation "B" => quaternionicSiegelCompactLeviCoordinateAlgebra (p + 1) (q + 1)
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
private local instance : CommRing B := inferInstance
private local instance : HopfAlgebra ℂ B := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

variable (α : Weight (p + 1)) (β : Weight (q + 1)) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin (p + 1) ⊕ Fin (q + 1))
  (X : HC.{0} (quaternionicSymplecticPresentation (p + 1) (q + 1)).pair)
  (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
  (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation (p + 1) (q + 1)) X).IsIrreducible)
  (hlow : (originalQuaternionicCompactWeightData (p + 1) (q + 1)).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation (p + 1) (q + 1)) X).coaction δ)
  (hδ : (originalQuaternionicCompactWeightData (p + 1) (q + 1)).IsHighestWeight δ
    (originalQuaternionicRowWeight (p + 1) (q + 1) α β))

local notation "h23" => ABPTV.theorem23 (originalQuaternionicSymplecticCartanPair (p + 1) (q + 1))
local notation "C" => quaternionicSiegelBottomLayerCartan α β hα hβ i₀
local notation "I" => quaternionicSiegelBottomLayerInput α β hα hβ i₀ X δ hX hlow hδ
local notation "Q" => quaternionicSiegelProperParabolic (p + 1) (q + 1) α β hα hβ i₀
local notation "Z" => (I).selectedLevi h23
local notation "χ" => (Q).determinantPairCharacter
local notation "κ" => parabolicCharacterWeight (C) (χ)
local notation "T" => pairCharacterTwist (χ) (Z).inducing
local notation "Y" => quaternionicSelectedTwistedSiegelModule α β hα hβ i₀ X δ hX hlow hδ h23
local notation "Γ" => quaternionicSiegelUnitaryConjugation (p + 1) (q + 1) α β hα hβ i₀

private theorem exists_transferred_form {SourceForm TargetForm FormData : Type*}
    (f : SourceForm → FormData) (g : TargetForm → FormData) (p : FormData → Prop) (q : TargetForm → Prop)
    (hf : ∃ a, p (f a)) (hg : ∀ a, ∃ b, g b = f a)
    (he : ∀ a b, p (f a) → g b = f a → q b) :
    ∃ b, p (g b) ∧ q b := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg a
  exact ⟨b,hb.symm ▸ ha,he a b ha hb⟩

/-- Lemma 5.1 when both rows are nonempty, for the actual selected Siegel representation. The form is chosen
before the signature context, the directions, and the permitted reversals. -/
theorem original_lemma51_positive_ranks (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation (p + 1) (q + 1)) X) (hH : H.Nondegenerate) :
    (∀ value ∈ sites α β, 1 / 2 ≤ content (sites α β) value) ∧
    ∃ K : (Y).InvariantHermitianForm Γ, K.toForm.Nondegenerate ∧
      QuaternionicLemma51Transfer α β hα hβ i₀ X δ hX hlow hδ h23 H K := by
  refine ⟨fun _ hB ↦ content_ge_half hα hβ hB, ?_⟩
  have hf : ∃ f : (Z).LeviForm, f.toForm.Nondegenerate :=
    (ABPTV.BottomLayerInput.selectedLevi_hermiticity (I) h23).mp ⟨H,hH⟩
  exact exists_transferred_form (fun f : (Z).LeviForm ↦ f.toForm)
    (fun K : (Y).InvariantHermitianForm Γ ↦ K.toForm)
    (fun f ↦ f.Nondegenerate) (QuaternionicLemma51Transfer α β hα hβ i₀ X δ hX hlow hδ h23 H)
    hf (exists_quaternionicSelectedTwistedSiegel_form α β hα hβ i₀ X δ hX hlow hδ h23)
    (fun f K hf hK ↦ original_lemma51_form_transfer α β hα hβ i₀ X δ hX hlow hδ H hH f hf K hK)

end ClassicalFPP.SectionFive
