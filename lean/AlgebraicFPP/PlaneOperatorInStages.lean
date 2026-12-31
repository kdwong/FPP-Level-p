import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOuterTest
import AlgebraicFPP.PlaneWallSide

/-! The comparison on a common outer parabolic, before and after induction. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {A₀ : GKCoordinates A g} [hP : A₀.Presentation] {L₀ : GKCoordinates B m} [hM : L₀.Presentation]


namespace PlaneInduction
variable (O : NormalizedData A₀ L₀)
  (hb : EnvelopingCoaction.PreservesBracket A₀.adjoint)
  (χ : PairCharacter O.parabolicData.parabolicPair)
  {J₀ J₁ : Representations.{0} L₀} {U₀ U₁ : Representations.{0} A₀}
  (f : U₀ ⟶ U₁) (g₀ : J₀ ⟶ J₁)
local notation "D" => O.parameterFunctor χ hb

/-- Restriction in stages, with the comparison of the source and target
realizations retained. A scalar in the normalization can act on either isomorphism. -/
def InStages : Prop :=
  ∃ (e : U₀ ≅ (D).obj J₀) (e' : (D).obj J₁ ≅ U₁), f = e.hom ≫ (D).map g₀ ≫ e'.hom

theorem InStages.detects (H : InStages O hb χ f g₀)
    (hO : O.MeetsCompact) (hχ : χ.value.val = 1) {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (c : TauCeti.Comodule ℂ A Y)
    (hg : Detects (restricted c O) g₀) :
    Detects c f := by
  obtain ⟨e,e',rfl⟩ := H
  exact (induced c O hb χ J₀ hO hχ g₀ hg).transport e e'

#print axioms InStages.detects
end PlaneInduction
end ClassicalFPP.SectionSeven
