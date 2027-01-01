import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagPositivePieces
import AlgebraicFPP.WeakIntegralNormalization

/-! The outer integral in the tempered induction in stages. -/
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
    (F W : Representations.{0} Q ⥤ Representations.{0} P.pairCoordinates)
    {Z V : Representations.{0} Q}
    {U Y : Representations.{0} P.pairCoordinates}
    {D : CompactWeightData P}



/-- The usual compact realization of a normalized outer integral.
The pointwise formulas concern only the two induction functors. -/
structure Realization (b : F.obj Z ⟶ W.obj Z) where
  K : Type
  N : Type
  [measurable : MeasurableSpace N]
  μ : Measure N
  a : ℂ
  J : WeakIntegral.Family K μ a (F.obj Z).V (W.obj Z).V Z.V
  value : J.op 0 = linearMap b
  pointwise : ∀ q : Z ⟶ Z, WeakIntegral.Pointwise J J
    (linearMap q) (linearMap (F.map q)) (linearMap (W.map q))

attribute [instance] Realization.measurable

variable {F W} {b : F.obj Z ⟶ W.obj Z} (R : Realization F W b)

include R in
theorem Realization.commutes : Commutes F W b := by
  intro q
  have h := (R.pointwise q).at_endomorphism
  rw [R.value] at h
  exact Representations.hom_ext h

/-- A simple tempered coefficient is considered independently. The positive
standard image theorem applies to its own integral. Its scalar can be fixed by
the common compact normalization or by using the scalar of the outer integral. -/
def Realization.simpleImages (D : CompactWeightData P) : Prop :=
  ∀ (V : Representations.{0} Q) (i : V ⟶ Z), V.IsIrreducible →
    Function.Injective (linearMap i) →
    ∃ (c : F.obj V ⟶ W.obj V) (S : WeakIntegral.Family R.K R.μ R.a
      (F.obj V).V (W.obj V).V V.V),
      S.op 0 = linearMap c ∧
      WeakIntegral.Pointwise S R.J (linearMap i) (linearMap (F.map i)) (linearMap (W.map i)) ∧
      (R.J.scalar = S.scalar ∨ WeakIntegral.OnCopy S R.J
        (linearMap (F.map i)) (linearMap (W.map i))) ∧
      SectionThree.PositiveLanglandsImage D c

theorem Realization.on_summand (h : R.simpleImages D)
    (i : V ⟶ Z) (p : Z ⟶ V) (hv : V.IsIrreducible) (hip : i ≫ p = 𝟙 V) :
    ∃ c : F.obj V ⟶ W.obj V, F.map i ≫ b = c ≫ W.map i ∧
      SectionThree.PositiveLanglandsImage D c := by
  have hi : Function.Injective (linearMap i) :=
    (show Function.LeftInverse (linearMap p) (linearMap i)
      from fun x ↦ LinearMap.congr_fun (congrArg linearMap hip) x).injective
  obtain ⟨c,S,hs,he,hn,hc⟩ := h V i hv hi
  have H : (R.J.op 0).comp (linearMap (F.map i)) = (linearMap (W.map i)).comp (S.op 0) := by
    rcases hn with hn|hn
    · exact LinearMap.ext (he.specialize (Filter.Eventually.of_forall fun z ↦ congrFun hn z))
    exact hn.restriction he
  rw [R.value,hs] at H
  exact ⟨c,Representations.hom_ext H,hc⟩

theorem Realization.positive (h : R.simpleImages D)
    (V : Representations.{0} Q) (i : V ⟶ Z) (p : Z ⟶ V)
    (hv : V.IsIrreducible) (hip : i ≫ p = 𝟙 V) :
    SectionThree.PositiveLanglandsImage D (IntegralComparison.restrict F W b i p) := by
  obtain ⟨c,hc,H⟩ := R.on_summand h i p hv hip
  have eq : IntegralComparison.restrict F W b i p = c := by
    rw [IntegralComparison.restrict,← Category.assoc,hc,Category.assoc,← W.map_comp,
      hip,W.map_id,Category.comp_id]
  exact eq.symm ▸ H

#print axioms Realization.commutes
#print axioms Realization.on_summand
#print axioms Realization.positive
end PositiveIntegral
end ClassicalFPP.SectionSix
