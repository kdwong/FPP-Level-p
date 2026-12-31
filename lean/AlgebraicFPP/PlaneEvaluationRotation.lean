import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRootEvaluation

/-! Compatibility of evaluation with the compact directions of the fibre. -/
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
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {A₀ : GKCoordinates A g} [hP : A₀.Presentation] {L₀ : GKCoordinates B m} [hM : L₀.Presentation]

namespace PlaneInduction
variable (F₀ : NormalizedData A₀ L₀)
    (hb : EnvelopingCoaction.PreservesBracket A₀.adjoint)
    (χ : PairCharacter F₀.parabolicData.parabolicPair) (D : Representations.{0} L₀)
    (H : F₀.parabolicData.parabolic)
    (hr : LinearMap.range F₀.parabolicData.radicalEmbedding = positiveAdjointSpace H.val)
local notation "J₀" => (F₀.parameterFunctor χ hb).obj D
local notation "ev₀" => F₀.parameterEvaluation hb χ D

theorem rotation (hχ : (χ.value:B) = 1)
    (T : AlgebraicGroupLieAlgebra ℂ B) (v : (J₀).V) :
    D.action (L₀.inclusion T) ((ev₀) v) =
      (ev₀) ((J₀).action (F₀.parabolicData.ambientPair.inclusion T) v) := by
  let y := F₀.parabolicData.parabolicPair.inclusion T
  have e : y.val = F₀.parabolicData.ambientPair.inclusion T :=
    DFunLike.congr_fun F₀.parabolicData.parabolic_inclusion T
  have f : F₀.parabolicData.projection y = L₀.inclusion T :=
    DFunLike.congr_fun F₀.parabolicData.projection_inclusion T
  have hz := tangentFunctional_groupLike_pow χ.value T 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at hz
  rw [← e,F₀.parameterEvaluation_action,f]
  have hn (α : PairCharacter F₀.parabolicData.parabolicPair) (hα : (α.value:B) = 1) :
      α.differential y = 0 := (α.tangent T).trans (by rw [hα]; exact hz)
  rw [hn _ hχ,hn _ F₀.compact_trivial,zero_add,zero_smul,add_zero]

#print axioms rotation
end PlaneInduction
end ClassicalFPP.SectionSeven
