import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralPositiveRestriction

/-! The inner tempered isomorphism carries the selected subrepresentation into the opposite induction. -/
noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open SectionSeven SectionSeven.IntegralComparison
open SectionSix Module SpinClifford Axes Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
open OrdinaryGrading
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation]

open Representations MeasureTheory
namespace PositiveIntegral
variable {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
    {Q : GKCoordinates B m} [Q.Presentation]
    (F : Representations.{0} Q ⥤ Representations.{0} P.pairCoordinates)
    {Z V : Representations.{0} Q}
    {U Y : Representations.{0} P.pairCoordinates}
    {D : CompactWeightData P}



/-- The factorization of the full integral into an outer integral followed by
induction of the isomorphism at parameter zero on the inner Levi. -/
structure Factored (D : CompactWeightData P) (e : U ≅ F.obj Z) (f : U ⟶ Y) where
  W : Representations.{0} Q ⥤ Representations.{0} P.pairCoordinates
  Z' : Representations.{0} Q
  inner : Z ≅ Z'
  target : W.obj Z' ≅ Y
  outer : F.obj Z ⟶ W.obj Z
  integral : Realization F W outer
  simple : integral.simpleImages D
  product : f = e.hom ≫ outer ≫ W.map inner.hom ≫ target.hom

variable {F} {e : U ≅ F.obj Z} {f : U ⟶ Y}

/-- On a split simple summand, the inclusion on the opposite side is the
induction of the transported inclusion into the opposite tempered module. -/
theorem Factored.transport (H : Factored F D e f) (i : V ⟶ Z) (p : Z ⟶ V)
    (hv : V.IsIrreducible) (hip : i ≫ p = 𝟙 V) :
    ∃ c : F.obj V ⟶ H.W.obj V,
    (F.map i ≫ e.inv) ≫ f = c ≫ H.W.map (i ≫ H.inner.hom) ≫ H.target.hom ∧
    SectionThree.PositiveLanglandsImage D c := by
  obtain ⟨c,hc,h⟩ := H.integral.on_summand H.simple i p hv hip
  refine ⟨c,?_,h⟩
  refine (congrArg (fun l ↦ (F.map i ≫ e.inv) ≫ l) H.product).trans ?_
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, hc, H.W.map_comp]
  simp only [Category.assoc]

def Factored.restricted (H : Factored F D e f) :
    RestrictedPositive F D e f where
  opposite := H.W
  target := H.target.symm.trans (H.W.mapIso H.inner).symm
  long := H.outer
  formula := H.product
  commute := H.integral.commutes
  image := H.integral.positive H.simple

#print axioms Factored.transport
#print axioms Factored.restricted
end PositiveIntegral
end ClassicalFPP.SectionSix
