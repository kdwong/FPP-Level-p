import ClassicalFPP.SelectedInducingSummand
import ClassicalFPP.SectionFourSplitFlagEvaluation
import ClassicalFPP.SectionFourOriginalCompactSemisimple
import ClassicalFPP.SectionFourOriginalCompactWeightData
import ClassicalFPP.SplitRelativeFlag

/-! A fixed summand of the zero induction over the full ray. -/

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

/-- The projection can be chosen in the zero Levi. For each
parameter its induced map followed by the full long operator
has the prescribed irreducible quotient as its image. -/
theorem split_selected_projection {V : Type} (o : V)
    (c : Fin n → ℝ) (T : GKModule.{0} (L c)) (hT : T.HasFiniteIrreducibleSum)
    (χ : V → PairCharacter (lemma47SplitNormalizedData c).parabolicData.parabolicPair)
    (hχ : ∀ v, ((χ v).value : B c) = 1)
    {X Q W : V → GKModule.{0} P}
    (δ : CompactType K) (hQ : ∀ v, (Q v).IsIrreducible)
    (hδ : ∀ v, δ.Occurs (Q v).coaction)
    (hm : ∀ v, letI := δ.action; letI := (X v).coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A₀ (Fin δ.dim → ℂ) (X v).V) = 1)
    (q : ∀ v, X v ⟶ Q v) (hq : ∀ v, Function.Surjective (GKModule.linearMap (q v)))
    (a : ∀ v, X v ⟶ W v) :
    let G := fun v ↦ (lemma47SplitNormalizedData c).parameterFunctor (χ v) (P₀).preservesBracket
    ∀ e : ∀ v, X v ≅ (G v).obj T,
    (∀ v {k : ℕ} {U : Fin k → GKModule.{0} (L c)} (b : Bicone U),
      (∀ i, (U i).IsIrreducible) → ∀ (f : T ≅ b.pt) (i : Fin k),
      SectionThree.PositiveLanglandsImage (originalNativeCompactWeightData n)
        ((G v).map (b.ι i ≫ f.inv) ≫ (e v).inv ≫ a v)) →
    ∃ p : T ⟶ T, p ≫ p = p ∧
      ∀ v, let r := (e v).hom ≫ (G v).map p ≫ (e v).inv
        r ≫ q v = q v ∧ r ≫ a v ≠ 0 ∧
        (GKModule.linearMap (r ≫ a v)).ker = (GKModule.linearMap (q v)).ker := by
  intro G e ha
  obtain ⟨k, U, b, ⟨hb⟩, hi, ⟨f⟩⟩ := hT
  have hc (v : V) (i : Fin k) :
      δ.Occurs ((G v).obj (U i)).coaction ↔ δ.Occurs ((G o).obj (U i)).coaction := by
    obtain ⟨j, hj, _⟩ := splitFlag_compactEquiv c (U i) (χ v) (χ o) (hχ v) (hχ o)
    exact compactType_occurs_iff_of_bijectiveRationalHom _ _ j hj δ
  obtain ⟨i, _, hs⟩ := SectionThree.selected_inducing_summand (originalNativeCompactWeightData n)
    (originalCompact_isLinearlyReductive n) (lemma47SplitNormalizedData c)
    (P₀).preservesBracket χ o b hb f q hq hQ δ hδ hm a hc e (fun v ↦ ha v b hi f)
  refine ⟨f.hom ≫ b.π i ≫ b.ι i ≫ f.inv, ?_, hs⟩
  simp

end ClassicalFPP.SectionFour
