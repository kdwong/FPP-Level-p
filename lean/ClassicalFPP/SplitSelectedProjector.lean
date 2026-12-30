import AlgebraicFPP.Symplectic.MultiplicityProjection
import AlgebraicFPP.Symplectic.SupportedQuotient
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
set_option maxHeartbeats 920000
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
    (c : Fin n → ℝ) (T : Representations.{0} (L c)) (hT : T.LocallyFiniteSum)
    (χ : V → PairCharacter (lemma47SplitNormalizedData c).parabolicData.parabolicPair)
    (hχ : ∀ v, ((χ v).value : B c) = 1)
    {X Q W : V → Representations.{0} P}
    (δ : CompactType K) (hQ : ∀ v, (Q v).IsIrreducible)
    (hδ : ∀ v, δ.Occurs (Q v).coaction)
    (hm : ∀ v, letI := δ.action; letI := (X v).coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A₀ (Fin δ.dim → ℂ) (X v).V) = 1)
    (q : ∀ v, X v ⟶ Q v) (hq : ∀ v, Function.Surjective (Representations.linearMap (q v)))
    (a : ∀ v, X v ⟶ W v) :
    let G := fun v ↦ (lemma47SplitNormalizedData c).parameterFunctor (χ v) (P₀).preservesBracket
    ∀ e : ∀ v, X v ≅ (G v).obj T,
    (∀ v {k : ℕ} {U : Fin k → Representations.{0} (L c)} (b : Bicone U),
      (∀ i, (U i).IsIrreducible) → ∀ (f : T ≅ b.pt) (i : Fin k),
      SectionThree.PositiveLanglandsImage (originalNativeCompactWeightData n)
        ((G v).map (b.ι i ≫ f.inv) ≫ (e v).inv ≫ a v)) →
    ∃ p : T ⟶ T, p ≫ p = p ∧
      ∀ v, let r := (e v).hom ≫ (G v).map p ≫ (e v).inv
        r ≫ q v = q v ∧ r ≫ a v ≠ 0 ∧
        (Representations.linearMap (r ≫ a v)).ker = (Representations.linearMap (q v)).ker := by
  intro G e ha
  obtain ⟨k, U, b, f, hi, i, hs⟩ :=
    split_summand_for_quotient c T hT (χ o) (e o) (q o) (hq o) (hQ o)
  have hred := originalCompact_isLinearlyReductive n
  have hu : δ.Occurs ((G o).obj (U i)).coaction :=
    SectionThree.compactType_lifts hred _ hs δ (hδ o)
  have hc (v : V) (i : Fin k) :
      δ.Occurs ((G v).obj (U i)).coaction ↔ δ.Occurs ((G o).obj (U i)).coaction := by
    obtain ⟨j, hj, _⟩ := splitFlag_compactEquiv c (U i) (χ v) (χ o) (hχ v) (hχ o)
    exact compactType_occurs_iff_of_bijectiveRationalHom _ _ j hj δ
  refine ⟨f.hom ≫ b.π i ≫ b.ι i ≫ f.inv, by simp, ?_⟩
  intro v
  let j := (G v).map (b.ι i ≫ f.inv) ≫ (e v).inv
  let r := (e v).hom ≫ (G v).map (f.hom ≫ b.π i)
  have hjr : j ≫ r = 𝟙 ((G v).obj (U i)) := by
    simp only [j, r, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Functor.map_comp]
    simp
  have hp := SectionThree.projected_kernel_of_occurrence (originalNativeCompactWeightData n)
    j r hjr (q v) (hq v) (hQ v) hred δ (hδ v) ((hc v i).mpr hu) (hm v) (a v) (ha v b hi f i)
  simpa only [j, r, Functor.map_comp, Category.assoc] using hp

end ClassicalFPP.SectionFour
