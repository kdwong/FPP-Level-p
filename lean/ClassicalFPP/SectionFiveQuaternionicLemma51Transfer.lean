import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFiveQuaternionicSelectedSiegel
import ClassicalFPP.SectionFiveQuaternionicReversedLowest
import ClassicalFPP.SectionFiveQuaternionicReversedRows
import ClassicalFPP.SectionFiveQuaternionicSiegelDeterminantComparison
import ClassicalFPP.SectionFourActualUnitaryPredicateTransport

/-! The original quaternionic directional transfer, including permitted reversals. -/

noncomputable section
open Langlands.HarishChandra
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

private theorem parallelogram_ranks_pos {r s : ℕ} (d : UnitaryBlockDatum r s)
    (k : Fin d.length) (hd : d.IsValid) (hk : (d.block k).IsParallelogram) : 0 < r ∧ 0 < s := by
  have he : (d.block k).topSize = (d.block k).bottomSize := by
    rcases hk with hk | hk <;> simpa only [hk] using (hd.1 k).2.1
  have hp : 0 < (d.block k).topSize := by have ht := (hd.1 k).1; omega
  have hq : 0 < (d.block k).bottomSize := he ▸ hp
  have ht : 0 < (Finset.univ.filter fun i ↦ d.topBlock i = k).card := (hd.2.2.1 k).symm ▸ hp
  have hb : 0 < (Finset.univ.filter fun j ↦ d.bottomBlock j = k).card := (hd.2.2.2.1 k).symm ▸ hq
  obtain ⟨i, _⟩ := Finset.card_pos.mp ht
  obtain ⟨j, _⟩ := Finset.card_pos.mp hb
  exact ⟨lt_of_le_of_lt (Nat.zero_le i.val) i.isLt, lt_of_le_of_lt (Nat.zero_le j.val) j.isLt⟩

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

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
  (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
  (δ : CompactType (quaternionicCompactProductCoordinateAlgebra p q))
  (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible)
  (hlow : (originalQuaternionicCompactWeightData p q).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction δ)
  (hδ : (originalQuaternionicCompactWeightData p q).IsHighestWeight δ
    (originalQuaternionicRowWeight p q α β))
  (h23 : ABPTV.Theorem23Statement (originalQuaternionicSymplecticCartanPair p q))
local notation "C" => quaternionicSiegelBottomLayerCartan α β hα hβ i₀
local notation "I" => quaternionicSiegelBottomLayerInput α β hα hβ i₀ X δ hX hlow hδ
local notation "Q" => quaternionicSiegelProperParabolic p q α β hα hβ i₀
local notation "Z" => (I).selectedLevi h23
local notation "χ" => (Q).determinantPairCharacter
local notation "κ" => parabolicCharacterWeight (C) (χ)
local notation "T" => pairCharacterTwist (χ) (Z).inducing
local notation "Y" => quaternionicSelectedTwistedSiegelModule α β hα hβ i₀ X δ hX hlow hδ h23
local notation "Γ" => quaternionicSiegelUnitaryConjugation p q α β hα hβ i₀

/-- Directional transfer for the actual selected representation and all permitted reversals. -/
def QuaternionicLemma51Transfer (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation p q) X)
    (K : (Y).InvariantHermitianForm Γ) : Prop :=
  ∀ (F : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q)
    (hγ : F.conjugation = Γ),
    (∀ μ hμ, (compactUnitaryFactorCoordinates p q).HasHighestWeight
      (F.compactType μ hμ) μ) →
    let HY := (hγ.symm ▸ K : (Y).InvariantHermitianForm F.conjugation)
    (∀ direction i j,
      F.PositiveOnModule (Y) HY (quaternionicUnitaryWeight α β) →
      F.DirectionalWitnessOnModule (Y) HY (quaternionicUnitaryWeight α β) direction i j →
      1 < content (sites α β) (if direction = .plus then site β j else site α i) →
      IndefiniteOn H.toForm (ABPTV.firstLevel (quaternionicSymplecticPresentation p q) D X)) ∧
    (∀ (M : UnitaryMatrixCoordinates F), M.RealizesBlockData → F.ParallelogramReversalStatement →
      ∀ (d : UnitaryBlockDatum p q) (k : Fin d.length),
        d.IsValid → (d.block k).IsParallelogram → quaternionicUnitaryWeight α β = d.lowestWeight →
        (F.representation d ≅ Y) →
        (Nonempty (F.representation (d.reversed k) ≅ Y) ↔ ∀ t, (d.block k).exponent t ≠ 0) ∧
        ((∀ t, (d.block k).exponent t ≠ 0) →
          ∃ (f : F.representation (d.reversed k) ≅ Y) (a : Weight p) (b : Weight q),
            Antitone a ∧ Antitone b ∧ quaternionicUnitaryWeight a b = (d.reversed k).lowestWeight ∧
            sites a b = sites α β ∧
            (∃ δ' : CompactType (quaternionicCompactProductCoordinateAlgebra p q),
              (D).IsHighestWeight δ' (originalQuaternionicRowWeight p q a b) ∧
                (D).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction δ') ∧
            ∀ direction i j,
              F.PositiveOn (d.reversed k) (HY.pullback f.hom) (d.reversed k).lowestWeight →
              F.DirectionalWitness (d.reversed k) (HY.pullback f.hom) direction i j →
              1 < content (sites a b) (if direction = .plus then site b j else site a i) →
              IndefiniteOn H.toForm (ABPTV.firstLevel (quaternionicSymplecticPresentation p q) D X)))

/-- An empty row excludes every directional witness and every valid parallelogram block. -/
theorem quaternionicLemma51Transfer_of_empty_row (hempty : p = 0 ∨ q = 0)
    (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation p q) X) (K : (Y).InvariantHermitianForm Γ) :
    QuaternionicLemma51Transfer α β hα hβ i₀ X δ hX hlow hδ h23 H K := by
  intro F hγ hcompact
  constructor
  · intro direction i j hpos hwit hc
    exfalso
    rcases hempty with hp | hq
    · have hi := i.isLt
      omega
    · have hj := j.isLt
      omega
  · intro M hM hrev d k hd hk hweight e
    have hpq := parallelogram_ranks_pos d k hd hk
    exfalso
    rcases hempty with hp | hq <;> omega

end ClassicalFPP.SectionFive
