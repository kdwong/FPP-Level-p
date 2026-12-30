import ClassicalFPP.PositiveLowestQuotients
import AlgebraicFPP.Symplectic.InducedSummands
import ClassicalFPP.SectionFourSplitFlagEvaluation
import ClassicalFPP.SectionFourOriginalCompactSemisimple
import ClassicalFPP.SectionFourOriginalCompactWeightData
import ClassicalFPP.SplitRelativeFlag

/-! Selection of one irreducible inducing summand at the initial parameter. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open SectionThree Representations

section
variable {A₀ g₀ B l : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
    {L : GKCoordinates B l} [L.Presentation]

/-- A surjection to an irreducible representation restricts to a
surjection on some irreducible inducing summand. -/
theorem supported_summand_for_quotient
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates L)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔
      P.pairCoordinates.inclusion.range.toSubmodule = ⊤)
    (T : Representations.{0} L) (hT : T.LocallyFiniteSum)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    {X Y : Representations.{0} P.pairCoordinates}
    (e : X ≅ (N.parameterFunctor χ P.preservesBracket).obj T)
    (q : X ⟶ Y) (hq : Function.Surjective (linearMap q))
    (hY : Y.IsIrreducible) :
    ∃ (k : ℕ) (U : Fin k → Representations.{0} L) (b : Bicone U) (f : T ≅ b.pt),
      (∀ i, (U i).IsIrreducible) ∧
      ∃ i, Function.Surjective (linearMap (((N.parameterFunctor χ P.preservesBracket).mapBicone b).ι i ≫
        (e ≪≫ (N.parameterFunctor χ P.preservesBracket).mapIso f).inv ≫ q)) := by
  classical
  let _ := hY.1
  obtain ⟨y, hy⟩ := exists_ne (0 : Y.V)
  obtain ⟨x, rfl⟩ := hq y
  obtain ⟨k, U, b, f, hi, hs⟩ :=
    N.finite_induced_support P.preservesBracket T χ hT hA hspan e x
  let a := (N.parameterFunctor χ P.preservesBracket).mapBicone b
  let E' := e ≪≫ (N.parameterFunctor χ P.preservesBracket).mapIso f
  obtain ⟨i, h⟩ : ∃ i, a.ι i ≫ E'.inv ≫ q ≠ 0 := by
    by_contra! h
    apply hy
    have hz (i : Fin k) :
        linearMap q (linearMap ((E'.hom ≫ a.π i) ≫ a.ι i ≫ E'.inv) x) = 0 := by
      change linearMap (a.ι i ≫ E'.inv ≫ q) (linearMap (E'.hom ≫ a.π i) x) = 0
      rw [h, linearMap_zero, LinearMap.zero_apply]
    have he := congrArg (linearMap q) hs
    rw [map_sum] at he
    exact he.symm.trans (Finset.sum_eq_zero (fun i _ ↦ hz i))
  exact ⟨k, U, b, f, hi, i, surjective_of_nonzero_of_irreducible _ hY h⟩

/-- A lowest compact type is lowest on some induced summand. -/
theorem supported_summand_for_lowest
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates L)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔
      P.pairCoordinates.inclusion.range.toSubmodule = ⊤)
    (hred : RationalComodule.IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
    (D : CompactWeightData P)
    (T : Representations.{0} L) (hT : T.LocallyFiniteSum)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    {X : Representations.{0} P.pairCoordinates}
    (e : X ≅ (N.parameterFunctor χ P.preservesBracket).obj T)
    {δ : CompactType A₀} (hδ : (D).IsLowest (V := X.V) X.coaction δ) :
    ∃ (k : ℕ) (U : Fin k → Representations.{0} L) (b : Bicone U) (f : T ≅ b.pt),
      (∀ i, (U i).IsIrreducible) ∧ ∃ i, (D).IsLowest (V := ((N.parameterFunctor χ P.preservesBracket).obj (U i)).V) ((N.parameterFunctor χ P.preservesBracket).obj (U i)).coaction δ := by
  classical
  let _ := X.coaction
  let _ := δ.action
  obtain ⟨t, ht⟩ := hδ.1
  obtain ⟨u, hu⟩ : ∃ u, t u ≠ 0 := by
    by_contra! h
    exact ht (LinearMap.ext h)
  obtain ⟨k, U, b, f, hi, hs⟩ :=
    N.finite_induced_support P.preservesBracket T χ hT hA hspan e (t u)
  let a := (N.parameterFunctor χ P.preservesBracket).mapBicone b
  let E' := e ≪≫ (N.parameterFunctor χ P.preservesBracket).mapIso f
  obtain ⟨i, h⟩ : ∃ i, linearMap (E'.hom ≫ a.π i) (t u) ≠ 0 := by
    by_contra! h
    apply hu
    refine hs.symm.trans (Finset.sum_eq_zero ?_)
    intro i _
    change linearMap (a.ι i ≫ E'.inv) (linearMap (E'.hom ≫ a.π i) (t u)) = 0
    rw [h, map_zero]
  have hp : Function.Surjective (linearMap (E'.hom ≫ a.π i)) := by
    intro y
    refine ⟨linearMap (a.ι i ≫ E'.inv) y, ?_⟩
    have he : (a.ι i ≫ E'.inv) ≫ E'.hom ≫ a.π i = 𝟙 ((N.parameterFunctor χ P.preservesBracket).obj (U i)) := by simp
    exact LinearMap.congr_fun (congrArg linearMap he) y
  let Y := (N.parameterFunctor χ P.preservesBracket).obj (U i)
  let q : X ⟶ Y := E'.hom ≫ a.π i
  letI := Y.coaction
  let t' := toComoduleHom (morphism_intertwines q)
  refine ⟨k, U, b, f, hi, i, lowest_of_surjection hred q hp hδ ⟨t'.comp t, ?_⟩⟩
  exact fun hz ↦ h (LinearMap.congr_fun hz u)

end
end ClassicalFPP.OrdinaryInduction.NormalizedData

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


open SectionThree Representations
local notation "D" => originalNativeCompactWeightData n
local notation "G" c:max χ:max =>
  ((lemma47SplitNormalizedData c).parameterFunctor χ (P₀).preservesBracket)

private local instance (a : Fin n → ℝ) : Module.Flat ℂ (B a) :=
  @Module.Flat.of_free ℂ (B a) _ _ _ (Module.Free.of_divisionRing ℂ (B a))

/-- A surjection to an irreducible representation restricts to a
surjection on some irreducible inducing summand. -/
theorem split_summand_for_quotient
    (c : Fin n → ℝ) (T : Representations.{0} (lemma47SplitLeviPair c))
    (hT : T.LocallyFiniteSum)
    (χ : PairCharacter (lemma47SplitNormalizedData c).parabolicData.parabolicPair)
    {X Y : Representations.{0} (originalSymplecticCartanPair n).pairCoordinates} (e : X ≅ (G c χ).obj T)
    (q : X ⟶ Y) (hq : Function.Surjective (linearMap q))
    (hY : Y.IsIrreducible) :
    ∃ (k : ℕ) (U : Fin k → Representations.{0} (L c)) (b : Bicone U) (f : T ≅ b.pt),
      (∀ i, (U i).IsIrreducible) ∧
      ∃ i, Function.Surjective (linearMap (((G c χ).mapBicone b).ι i ≫
        (e ≪≫ (G c χ).mapIso f).inv ≫ q)) :=
  (lemma47SplitNormalizedData c).supported_summand_for_quotient («P» := P₀)
    (compactCoordinateAlgebraicPointsSeparate n)
    (lemma47_original_parabolic_compact_tangent_span n c)
    T hT χ e q hq hY

/-- A lowest compact type is lowest on some induced summand. -/
theorem split_summand_for_lowest
    (c : Fin n → ℝ) (T : Representations.{0} (lemma47SplitLeviPair c))
    (hT : T.LocallyFiniteSum)
    (χ : PairCharacter (lemma47SplitNormalizedData c).parabolicData.parabolicPair)
    {X : Representations.{0} (originalSymplecticCartanPair n).pairCoordinates} (e : X ≅ (G c χ).obj T)
    {δ : CompactType K} (hδ : (D).IsLowest (V := X.V) X.coaction δ) :
    ∃ (k : ℕ) (U : Fin k → Representations.{0} (L c)) (b : Bicone U) (f : T ≅ b.pt),
      (∀ i, (U i).IsIrreducible) ∧ ∃ i, (D).IsLowest (V := ((G c χ).obj (U i)).V) ((G c χ).obj (U i)).coaction δ :=
  (lemma47SplitNormalizedData c).supported_summand_for_lowest («P» := P₀)
    (compactCoordinateAlgebraicPointsSeparate n)
    (lemma47_original_parabolic_compact_tangent_span n c)
    (originalCompact_isLinearlyReductive n) D T hT χ e hδ

end ClassicalFPP.SectionFour
