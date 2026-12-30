import AlgebraicFPP.RelativeNormalizedKernel
import AlgebraicFPP.RelativeNormalizedAction
import AlgebraicFPP.CoverLieEquivalence
import AlgebraicFPP.ConnectedAlgebraicCover

/-! Recovery of a Levi module from its normalized parabolic coefficient. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace SectionFour.RelativeNormalizedInductionData
open RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g l : Type}
  [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N : RelativeNormalizedInductionData P L)
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
  (j : l →ₗ⁅ℂ⁆ N.parabolic) (hi : j.comp L.inclusion = N.parabolicPair.inclusion)
  (hj : ∀ z, N.projection (j z) = z)

/-- Recover the coefficient on the Levi by subtracting the
nilradical determinant before restricting along a Lie section. -/
def onLevi (V : Representations.{0} N.parabolicPair) : Representations.{0} L :=
  inflate j hi (GKCoordinates.inclusion_adjoint L N.parabolicPair hc j hi)
    (pairCharacterTwist (inversePairCharacter N.determinant) V)

include hj in
theorem onLevi_action (V : Representations.{0} N.parabolicPair) (hV : N.NormalizedKernel V)
    (x : N.parabolic) (v : V.V) :
    (N.onLevi hc j hi V).action (N.projection x) v =
      V.action x v - LinearMap.trace ℂ N.radical.V (N.radical.action x) • v := by
  let U := pairCharacterTwist (inversePairCharacter N.determinant) V
  change U.action (j (N.projection x)) v = _
  have e : U.action (j (N.projection x)) = U.action x := N.untwist_projection j hj V hV x
  rw [e]
  unfold U
  rw [pairCharacterTwist_action,inversePairCharacter_differential,N.determinant_apply,
    neg_smul,sub_eq_add_neg]

include hj in
/-- On a connected compact group the Lie identity suffices for
recovery, including the full algebraic compact action. -/
def normalizedIso (V : Representations.{0} N.parabolicPair) (hV : N.NormalizedKernel V) :
    N.normalizedInflationFunctor.obj (N.onLevi hc j hi V) ≅ V := by
  let U := N.onLevi hc j hi V
  refine isoOfLinearEquiv (LinearEquiv.refl ℂ V.V)
    (intertwines_of_lie hc (N.normalizedInflationFunctor.obj U) V LinearMap.id ?_)
  intro x v
  let y : V.V := v
  have ha := N.onLevi_action hc j hi hj V hV x y
  change (N.normalizedInflationFunctor.obj U).action x y = V.action x y
  refine (N.normalized_action_trace U x y).trans ?_
  exact (congrArg (fun z : V.V ↦ z +
    LinearMap.trace ℂ N.radical.V (N.radical.action x) • y) ha).trans (sub_add_cancel _ _)

end SectionFour.RelativeNormalizedInductionData

end ClassicalFPP
