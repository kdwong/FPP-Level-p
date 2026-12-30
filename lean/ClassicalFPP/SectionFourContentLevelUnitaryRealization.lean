import AlgebraicFPP.Symplectic.UnitaryTemperedPacket
import ClassicalFPP.SectionThreeUnitary
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourContentTransformSelectedSpectralGap
import ClassicalFPP.SectionFourContentTransformUnitaryNormalization
import ClassicalFPP.SectionFourContentTransformNoWitness
import ClassicalFPP.SectionFourContentChainUnitaryFundamental

/-! Genuine unitary realizations of an actual chosen signed-level factor. -/

noncomputable section
open Langlands.HarishChandra
open CategoryTheory Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
open scoped ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The usual unitary correspondence on the actual chosen factor, including
its selected representation and exact prescribed compact lowest weight.
The signature assertions are the conclusions of Theorems 3.1 and
3.2 for the unitary group of this factor. -/
structure ContentLevelUnitaryRealization {n : ℕ} (c : Fin n → ℝ)
    (a : ℝ) (ha : 0 < a) (μ : Fin n → ℤ)
    (Y : Representations.{0} (originalGradedLeviPair
      ((contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card)
      (c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inl))) where
  unitary : UnitarySignatureContext (originalGradedLeviPair
    ((contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card)
    (c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inl))
    (contentLevelIndexSet c a).card (contentLevelIndexSet c (-a)).card
  conjugation_eq : unitary.conjugation = originalGradedLeviPairConjugation
    ((contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card)
    (c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inl)
  standard : (contentLocalNativeUnitaryMatrixCoordinates c a ha unitary conjugation_eq).IsStandard
  theorem31 : unitary.Theorem31Statement
  theorem32 : unitary.Theorem32Statement
  datum : UnitaryBlockDatum (contentLevelIndexSet c a).card (contentLevelIndexSet c (-a)).card
  valid : datum.IsValid
  local_weight : contentLocalTwistedWeight c a μ = datum.lowestWeight
  iso : unitary.representation datum ≅ Y

/-- An actual axis of the chosen signed level supplies a block of every
genuine realization, without an independent nonemptiness premise. -/
theorem ContentLevelUnitaryRealization.block_nonempty {n : ℕ}
    {c : Fin n → ℝ} {a : ℝ} {ha : 0 < a} {μ : Fin n → ℤ}
    {Y : Representations.{0} (originalGradedLeviPair
      ((contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card)
      (c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inl))}
    (R : ContentLevelUnitaryRealization c a ha μ Y) (x : Fin n) (hx : |c x| = a) :
    Nonempty (Fin R.datum.length) := by
  rcases contentLevelIndex_cover c a x hx with ⟨i, _⟩ | ⟨j, _⟩
  · exact ⟨R.datum.topBlock i⟩
  · exact ⟨R.datum.bottomBlock j⟩

section Classification

attribute [local instance] LieRing.ofAssociativeRing
variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "m" => p + q
local notation "t" => c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inl
local notation "P" => originalGradedLeviPair m t
local notation "Γ" => originalGradedLeviPairConjugation m t

/-- A standard unitary family on the compact coordinates of the signed level. -/
structure ContentLevelUnitaryClassification where
  unitary : UnitarySignatureContext P p q
  conjugation_eq : unitary.conjugation = Γ
  standard : (contentLocalNativeUnitaryMatrixCoordinates c a ha unitary conjugation_eq).IsStandard

/-- The hypotheses on a unitary factor. Its occurrence in the appropriate
induced series will be deduced from the ambient symplectic representation. -/
def ContentLevelUnitaryTheorems : Prop :=
  Nonempty (ContentLevelUnitaryClassification c a ha)

include ha in
/-- The folded compact weight of an antitone original row is dominant
integral on both factors. The reversed enumeration and the contragredient
sign on the negative axes preserve dominance. -/
theorem contentLocalTwistedWeight_dominantIntegral (μ : Fin n → ℤ) (hμ : Antitone μ) :
    (contentLocalTwistedWeight c a μ).IsDominantIntegral := by
  refine ⟨?_, ?_, fun _ ↦ ⟨_, rfl⟩, fun _ ↦ ⟨_, rfl⟩⟩
  · intro i j hij
    unfold contentLocalTwistedWeight
    dsimp
    rw [symplecticRadicalWeightCoefficient_positive_level c a ha _ (contentLevelIndex_level c a i),
      symplecticRadicalWeightCoefficient_positive_level c a ha _ (contentLevelIndex_level c a j)]
    have he := hμ ((contentLevelIndex c a).monotone hij)
    apply Int.cast_le.mpr
    omega
  · intro i j hij
    unfold contentLocalTwistedWeight
    dsimp
    rw [symplecticRadicalWeightCoefficient_negative_level c a ha _ (contentNegativeLevelIndex_level c a i),
      symplecticRadicalWeightCoefficient_negative_level c a ha _ (contentNegativeLevelIndex_level c a j)]
    have he := hμ ((contentLevelIndex c (-a)).monotone (Fin.rev_le_rev.mpr hij))
    have he' : μ (contentNegativeLevelIndex c a i) ≤ μ (contentNegativeLevelIndex c a j) := he
    apply Int.cast_le.mpr
    omega

end Classification

end ClassicalFPP.SectionFour
