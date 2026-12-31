import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCentralizer
import AlgebraicFPP.PlaneGroupedCoefficient
import AlgebraicFPP.PlaneSelectedOrder

/-! Restriction of the positive image to the selected coefficient.
The input from the Langlands image theorem applies to the grouped
standard module. It has no reference to the original projection. -/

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

open SignedOrder
namespace TemperedStage.OtherOrder
variable {r : ℕ} {M : Ray → Grade r → Representations.{0} P.pairCoordinates}
    {a d u : Grade r} {t : Ray}
    {ev : ∀ s, (M s a).V →ₗ[ℂ] E}
    {N : TemperedStage (P := P) (fun s ↦ M s a) ev}
    (L : N.OtherOrder (M t d))
    {J : Representations.{0} P.pairCoordinates}
    {U : Representations.{0} N.M}
    (i : U ⟶ N.Z) (p : N.Z ⟶ U)


variable {B n : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing n] [LieAlgebra ℂ n]
    {Q : GKCoordinates B n} [Q.Presentation]

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] in
/-- At a positive collision the only change of the inducing coefficient
is induction within the equal blocks. The reduction admits a residual
determinant operator on the zero block. -/
theorem restrict_grouped {y : Fin r → ℝ} (hy : ∀ k, 0 ≤ y k) (hd : Dominant y d)
    (hu : U.IsIrreducible) {Z : Representations.{0} Q}
    (G : ParityTensor.Grouping U Z)
    (hs : ParityTensor.Full G.small.T G.small.d)
    (hl : ParityTensor.Full G.large.T G.large.d)
    (F : NormalizedData P.pairCoordinates Q)
    (χ : PairCharacter F.parabolicData.parabolicPair)
    (e : L.induction.obj U ≅ (F.parameterFunctor χ P.preservesBracket).obj Z)
    {W : Representations.{0} P.pairCoordinates}
    (b : (F.parameterFunctor χ P.preservesBracket).obj Z ⟶ W)
    (inc : W ⟶ M t u) (hi : Function.Injective (linearMap inc))
    (f : M t d ⟶ M t u) (he : L.incl i ≫ f = e.hom ≫ b ≫ inc)
    (positive : StrictAfterGrouping y d → Z.IsIrreducible → PositiveImage.Retains D b) :
    L.PositiveRestriction i D f :=
  ⟨_,_,e,b,inc,positive (dominant_strict hd hy) (G.irreducible hu hs hl), hi, he⟩

end TemperedStage.OtherOrder
#print axioms TemperedStage.OtherOrder.restrict_grouped
end ClassicalFPP.SectionSeven
