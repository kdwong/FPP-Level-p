import AlgebraicFPP.Symplectic.QuaternionicLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFiveUnitaryChain
import ClassicalFPP.SectionFiveQuaternionicLemma51

/-! Comparison with the selected unitary representation of Lemma 5.1. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "D" => originalQuaternionicCompactWeightData p q
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
local notation "A" => quaternionicSiegelCompactLeviCoordinateAlgebra p q
private local instance : CommRing A := inferInstance
private local instance : HopfAlgebra ℂ A := inferInstance
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
  (X : HC.{0} (quaternionicSymplecticPresentation p q).pair)
  (μ : CompactType (quaternionicCompactProductCoordinateAlgebra p q))
  (hX : (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).IsIrreducible) (hlow : (originalQuaternionicCompactWeightData p q).IsLowest (ABPTV.inCoordinates (quaternionicSymplecticPresentation p q) X).coaction μ)
  (hμ : (originalQuaternionicCompactWeightData p q).IsHighestWeight μ
    (originalQuaternionicRowWeight p q α β))
  (h23 : ABPTV.Theorem23Statement (originalQuaternionicSymplecticCartanPair p q))

local notation "I" => quaternionicSiegelBottomLayerInput α β hα hβ i₀ X μ hX hlow hμ
local notation "Z" => (I).selectedLevi h23
local notation "Y" => quaternionicSelectedTwistedSiegelModule α β hα hβ i₀ X μ hX hlow hμ h23

local notation "λ₀" => quaternionicUnitaryWeight α β

/-- The maps of compact isotypic spaces from a chain to the selected Siegel
module, with both forms normalized on their prescribed lowest types. -/
def SiegelComparison {S : Set ℝ} (T : UnitaryChain S) : Prop :=
  ∃ (b : (Z).LeviForm) (U : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q)
    (K : (Y).InvariantHermitianForm U.conjugation),
    b.toForm.Nondegenerate ∧ (∀ x y : (Z).inducing.V, K.toForm x y = b.toForm x y) ∧
    (∀ ν hν, (compactUnitaryFactorCoordinates p q).HasHighestWeight (U.compactType ν hν) ν) ∧
    U.PositiveOnModule (Y) K (λ₀) ∧
    ∀ e i j, 1 < T.lowered e i j →
      let τ := T.d.lowestWeight.shift e i j
      T.U.IsDirectionalNeighbor T.d.lowestWeight τ e → ∀ hτ : τ.IsDominantIntegral,
      ∃ (a : Fin p) (d : Fin q),
        content (sites α β) (if e = .plus then site β d else site α a) = T.lowered e i j ∧
        U.IsDirectionalNeighbor (λ₀) ((λ₀).shift e a d) e ∧
        ∃ (ht : ((λ₀).shift e a d).IsDominantIntegral)
          (f : T.U.weightSpace T.d τ hτ →ₗ[ℂ] (U.compactType _ ht).isotypic (Y).coaction)
          (r : ℝ), 0 < r ∧ ∀ v, (K.toForm (f v) (f v)).re = r * (T.B.toForm v v).re

/-- A negative vector above content one would transfer to the first level
by Lemma 5.1. The comparison is made before the vector is chosen. -/
theorem excludes_large_of_comparison (H : ABPTV.InvariantHermitianForm (quaternionicSymplecticPresentation p q) X) (hH : H.Nondegenerate)
    (hdef : ¬ IndefiniteOn H.toForm (ABPTV.firstLevel (quaternionicSymplecticPresentation p q) D X))
    {S : Set ℝ} {T : UnitaryChain S}
    (cmp : SiegelComparison α β hα hβ i₀ X μ hX hlow hμ h23 T) :
    T.ExcludesLarge := by
  rintro e l k hc ⟨⟨hτ, v, hv, hv'⟩, hn⟩
  obtain ⟨b, U, K, hb, he, ht, hpos, tr⟩ := cmp
  obtain ⟨i, j, hsite, hdir, hθ, f, r, hr, hf⟩ := tr e l k hc hn hτ
  have hneg : U.DirectionalWitnessOnModule (Y) K (λ₀) e i j := by
    refine ⟨⟨hθ, _, (f ⟨v, hv⟩).property, ?_⟩, hdir⟩
    rw [hf]
    exact mul_neg_of_pos_of_neg hr hv'
  apply hdef
  cases p with
  | zero => exact Fin.elim0 i
  | succ p =>
    cases q with
    | zero => exact Fin.elim0 j
    | succ q =>
      let inp := quaternionicSiegelBottomLayerInput α β hα hβ i₀ X μ hX hlow hμ
      let L := inp.selectedLevi h23
      refine quaternionicSiegel_unitary_directional_transfer p q α β hα hβ i₀ X inp h23
        α β hα hβ ?_ H hH b hb U ht K he e i j hpos hneg (hsite.symm ▸ hc)
      let χ := (quaternionicSiegelProperParabolic (p + 1) (q + 1) α β hα hβ i₀).determinantPairCharacter
      refine ⟨characterTwistLeviType χ.value L.lowestType, ?_⟩
      simpa only [quaternionicUnitaryCoordinateWeight, quaternionicUnitaryWeight, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_one, Nat.cast_add, Nat.cast_one, add_assoc] using
        quaternionicSelectedSiegel_twisted_lowest α β hα hβ i₀ X μ hX hlow hμ h23

end ClassicalFPP.SectionFive
