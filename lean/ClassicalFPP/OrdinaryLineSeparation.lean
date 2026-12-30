import ClassicalFPP.OrdinaryInductionAffineAction

/-! Scalar evaluation on compact translates of ordinary induction. -/
noncomputable section
open CategoryTheory
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.OrdinaryInduction.NormalizedData
open SectionFour
universe u
variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [R : P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (Z : Representations.{u} L) (b : Z.V ≃ₗ[ℂ] ℂ)
local notation "Q" => N.parabolicData.parabolic
open Langlands.HarishChandra RationalComodule
variable (χ : PairCharacter N.parabolicData.parabolicPair)
local notation "M" => (CategoryTheory.Functor.obj (N.parameterFunctor χ hP) Z)
local notation "W" => (pairCharacterTwist χ (N.inflationFunctor.obj Z))
local notation "e" => (N.parameterEvaluation hP χ Z)
local notation "r₀" => N.parabolicData.compact.coordinate.toCoalgHom
local notation "r" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap

theorem line_separates (hspan : (Q).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (x y : (M).V)
    (h : ∀ k, b ((e) ((M).compactAction k x)) = b ((e) ((M).compactAction k y))) :
    x = y := by
  have hp : SeparatingPointFamily R.point := by
    intro a c ha
    apply R.separates
    intro p
    obtain ⟨k,rfl⟩ := R.point_surjective p
    exact ha k
  apply sub_eq_zero.mp
  apply N.parameterEvaluation_separating_compact_translates hP Z hspan
    R.pointsEquiv.toMonoidHom hp χ (x-y)
  intro k
  change (e) (atPoint (R.point k) (M).coaction (x-y)) = 0
  rw [← R.action_apply,Representations.action_coaction,map_sub,map_sub,sub_eq_zero]
  exact b.injective (h k)

end ClassicalFPP.OrdinaryInduction.NormalizedData
