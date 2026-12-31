import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactChange
import AlgebraicFPP.SpinTemperedFace
import AlgebraicFPP.PlaneThroughImage

/-! Sorting positive planes with a fixed tempered coefficient at zero.
The maps of the two ordinary inductions are compared on the same
inducing summand, even when more than one equality occurs. -/

noncomputable section
open CategoryTheory Representation Langlands.HarishChandra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule LieAlgebra Module
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 825000
set_option maxRecDepth 2600
set_option Elab.async false

namespace ClassicalFPP.SectionSeven
open SectionSix SectionFour SectionFive Representations OrdinaryInduction

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {E : Type} [AddCommGroup E] [Module ℂ E]
  {μ τ : CompactType A} {D : CompactWeightData P}

namespace TemperedStage
variable {X : Ray → Representations.{0} P.pairCoordinates}
  {ev : ∀ t, (X t).V →ₗ[ℂ] E} (N : TemperedStage (P := P) X ev)
  {Y : Representations.{0} P.pairCoordinates}

/-- Induction with the same zero Levi in another order. No agreement
of the positive radicals or the parabolic characters is required. -/
structure OtherOrder (Y : Representations.{0} P.pairCoordinates) where
  data : NormalizedData P.pairCoordinates N.M
  χ : PairCharacter data.parabolicData.parabolicPair
  trivial : (χ.value : N.B) = 1
  compact : data.parabolicData.compact.coordinate = N.N.parabolicData.compact.coordinate
  meets : data.MeetsCompact
  e : Y ≅ (data.parameterFunctor χ P.preservesBracket).obj N.Z

namespace OtherOrder
variable {N} (L : N.OtherOrder Y)
abbrev induction := L.data.parameterFunctor L.χ P.preservesBracket
variable {U : Representations.{0} N.M}
def incl (i : U ⟶ N.Z) : L.induction.obj U ⟶ Y := L.induction.map i ≫ L.e.inv
def proj (p : N.Z ⟶ U) : Y ⟶ L.induction.obj U := L.e.hom ≫ L.induction.map p

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem retract (i : U ⟶ N.Z) (p : N.Z ⟶ U) (hip : i ≫ p = 𝟙 U) :
    L.incl i ≫ L.proj p = 𝟙 (L.induction.obj U) :=
  QuaternionicRay.induced_split L.induction L.e i p hip

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem lowest (hn : N.N.MeetsCompact)
    (h : D.IsLowest ((N.inductionAt origin).obj U).coaction μ) :
    D.IsLowest (L.induction.obj U).coaction μ := by
  let := (L.induction.obj U).coaction
  let := ((N.inductionAt origin).obj U).coaction
  obtain ⟨f,hf,_⟩ := L.data.compact_change_order N.N P.preservesBracket L.χ (N.χ origin)
    U L.compact L.meets hn L.trivial (N.trivial origin)
  exact (isLowest_iff_of_bijectiveRationalHom D _ _ f hf μ).mpr h

include L in
omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
theorem compact_equiv (hn : N.N.MeetsCompact) (t : Ray)
    {H : Type} [Group H] (κ : H →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) :
    Nonempty ((compactAt κ Y).Equiv (compactAt κ (X t))) := by
  let := (L.induction.obj N.Z).coaction
  let := ((N.inductionAt t).obj N.Z).coaction
  obtain ⟨f,hf,_⟩ := L.data.compact_change_order N.N P.preservesBracket L.χ (N.χ t)
    N.Z L.compact L.meets hn L.trivial (N.trivial t)
  exact ⟨(compactAtIso κ L.e).trans
    ((pointEquivOfBijectiveRationalHom κ (L.induction.obj N.Z).coaction
      ((N.inductionAt t).obj N.Z).coaction f hf).trans (compactAtIso κ (N.stages t).symm))⟩

/-- Restriction in stages for the inclusion and the retraction of a
single summand suffices. No inverse to the change of order is used. -/
theorem commutes {t : Ray} (r : Y ⟶ X t) (i : U ⟶ N.Z) (p : N.Z ⟶ U)
    (u : L.induction.obj U ⟶ (N.inductionAt t).obj U)
    (hi : L.incl i ≫ r = u ≫ N.inclusion i t)
    (hp : r ≫ N.projection p t = L.proj p ≫ u) :
    (L.proj p ≫ L.incl i) ≫ r = r ≫ N.induce (p ≫ i) t := by
  rw [← N.projector i p, Category.assoc, hi, ← Category.assoc, ← hp, Category.assoc]

end OtherOrder
end TemperedStage
#print axioms TemperedStage.OtherOrder.lowest
#print axioms TemperedStage.OtherOrder.commutes
end ClassicalFPP.SectionSeven
