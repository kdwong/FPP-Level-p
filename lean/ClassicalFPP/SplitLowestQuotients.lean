import ClassicalFPP.PositiveLowestQuotients
import ClassicalFPP.SelectedInducingSummand
import ClassicalFPP.SectionFourSplitFlagEvaluation
import ClassicalFPP.SectionFourOriginalCompactSemisimple
import ClassicalFPP.SectionFourOriginalCompactWeightData
import ClassicalFPP.SplitRelativeFlag

/-! Continuation of the selected Langlands quotient through a fixed chamber. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


variable {n : ℕ}
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "res" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "par" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair n

local notation "A₀" => (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n)
local notation "E" => symplecticComplexification (I := Fin n)
local notation "P" => (originalSymplecticCartanPair n).pairCoordinates

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


local notation "K" => compactSymplecticCoordinateAlgebra n


open SectionThree
local notation "D" => originalNativeCompactWeightData n
local notation "G" c:max χ:max =>
  ((lemma47SplitNormalizedData c).parameterFunctor χ (P₀).preservesBracket)

variable (c : Fin n → ℝ) (T : GKModule.{0} (lemma47SplitLeviPair c))
    (hT : T.HasFiniteIrreducibleSum)

include hT in
/-- At the initial parameter, a lowest type of a standard module
already suffices to select a Langlands quotient. -/
theorem split_quotient_at_lowest
    (χ : PairCharacter (lemma47SplitNormalizedData c).parabolicData.parabolicPair)
    {X W : GKModule.{0} P}
    (δ : CompactType K) (hδ : (D).IsLowest X.coaction δ)
    (a : X ⟶ W) (e : X ≅ (G c χ).obj T)
    (ha : ∀ {k : ℕ} {U : Fin k → GKModule.{0} (L c)} (b : Bicone U),
      (∀ i, (U i).IsIrreducible) → ∀ (f : T ≅ b.pt) (i : Fin k),
      PositiveLanglandsImage D
        ((G c χ).map (b.ι i ≫ f.inv) ≫ e.inv ≫ a)) :
    ∃ (Q : GKModule.{0} P) (q : X ⟶ Q), Function.Surjective (GKModule.linearMap q) ∧
      Q.IsIrreducible ∧ HasFiniteMultiplicities Q.coaction ∧ (D).IsLowest Q.coaction δ := by
  obtain ⟨k, U, b, ⟨hb⟩, hi, ⟨f⟩⟩ := hT
  let E' := e ≪≫ (G c χ).mapIso f
  have hred := originalCompact_isLinearlyReductive n
  obtain ⟨i, h⟩ := initial_lowest_summand ((G c χ).mapBicone b)
    ((lemma47SplitNormalizedData c).parameterFunctor_tempered_bilimit χ (P₀).preservesBracket b hb)
    E' hred hδ
  refine quotient_on_lowest_summand ((G c χ).mapBicone b) E' hred i a ?_ h
  change PositiveLanglandsImage D
    ((G c χ).map (b.ι i) ≫ ((G c χ).map f.inv ≫ e.inv) ≫ a)
  simpa only [Functor.map_comp, Category.assoc] using ha b hi f i

include hT in
/-- Continue a given initial quotient in the same positive
chamber. Transport the lowest type on the selected summand
through the compact picture. At the base point the quotient is
literally the given representation. -/
theorem split_extend_lowest_quotient {V : Type} (o : V)
    (χ : V → PairCharacter (lemma47SplitNormalizedData c).parabolicData.parabolicPair)
    (hχ : ∀ v, ((χ v).value : B c) = 1)
    {X W : V → GKModule.{0} P} {Q₀ : GKModule.{0} P}
    (δ : CompactType K) (hQ : Q₀.IsIrreducible)
    (hδ : (D).IsLowest Q₀.coaction δ)
    (q₀ : X o ⟶ Q₀) (hq : Function.Surjective (GKModule.linearMap q₀))
    (a : ∀ v, X v ⟶ W v) (e : ∀ v, X v ≅ (G c (χ v)).obj T)
    (ha : ∀ v {k : ℕ} {U : Fin k → GKModule.{0} (L c)} (b : Bicone U),
      (∀ i, (U i).IsIrreducible) → ∀ (f : T ≅ b.pt) (i : Fin k),
      PositiveLanglandsImage D
        ((G c (χ v)).map (b.ι i ≫ f.inv) ≫ (e v).inv ≫ a v)) :
    ∃ (Q : V → GKModule.{0} P) (q : ∀ v, X v ⟶ Q v),
      Q o = Q₀ ∧ (∀ v, Function.Surjective (GKModule.linearMap (q v))) ∧
      (∀ v, (Q v).IsIrreducible) ∧ (∀ v, HasFiniteMultiplicities (Q v).coaction) ∧
      (∀ v, (D).IsLowest (Q v).coaction δ) := by
  classical
  obtain ⟨k, U, b, ⟨hb⟩, hi, ⟨f⟩⟩ := hT
  let F := fun v ↦ G c (χ v)
  let E' := fun v ↦ e v ≪≫ (F v).mapIso f
  have hred := originalCompact_isLinearlyReductive n
  have hl (v : V) (i : Fin k) :
      PositiveLanglandsImage D (((F v).mapBicone b).ι i ≫ (E' v).inv ≫ a v) := by
    change PositiveLanglandsImage D ((F v).map (b.ι i) ≫ ((F v).map f.inv ≫ (e v).inv) ≫ a v)
    simpa only [F, Functor.map_comp, Category.assoc] using ha v b hi f i
  obtain ⟨hfin, i, h⟩ := initial_lowest_summand_of_quotient ((F o).mapBicone b)
    ((lemma47SplitNormalizedData c).parameterFunctor_tempered_bilimit (χ o) (P₀).preservesBracket b hb)
    (E' o) hred (a o) (hl o) q₀ hq hQ hδ
  have hv (v : V) :
      ∃ (Y : GKModule.{0} P) (q : X v ⟶ Y),
        (v = o → Y = Q₀) ∧ Function.Surjective (GKModule.linearMap q) ∧
        Y.IsIrreducible ∧ HasFiniteMultiplicities Y.coaction ∧ (D).IsLowest Y.coaction δ := by
    by_cases ho : v = o
    · subst v
      exact ⟨Q₀, q₀, fun _ ↦ rfl, hq, hQ, hfin, hδ⟩
    obtain ⟨j, hj, _⟩ := splitFlag_compactEquiv c (U i) (χ o) (χ v) (hχ o) (hχ v)
    have hd := (isLowest_iff_of_bijectiveRationalHom D _ _ j hj δ).mp h
    obtain ⟨Y, q, hq'⟩ := quotient_on_lowest_summand ((F v).mapBicone b)
      (E' v) hred i (a v) (hl v i) hd
    exact ⟨Y, q, fun he ↦ (ho he).elim, hq'⟩
  choose Q q hs using hv
  exact ⟨Q, q, (hs o).1 rfl, fun v ↦ (hs v).2.1,
    fun v ↦ (hs v).2.2.1, fun v ↦ (hs v).2.2.2.1, fun v ↦ (hs v).2.2.2.2⟩

end ClassicalFPP.SectionFour
