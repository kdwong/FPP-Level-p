import AlgebraicFPP.RelativeLeviRecovery
import AlgebraicFPP.RelativeLifts
import AlgebraicFPP.ActionSubquotient

/-! Recovering a subquotient on the Levi after removing the determinant twist. -/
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

/-- The subquotient lifting property of a normalized coefficient in
relative right induction. -/
def LiftsFromSubquotients (Z : Representations.{0} P) (U : Representations.{0} L) : Prop :=
  ∀ V : Representations.{0} N.parabolicPair, N.NormalizedKernel V →
    Representations.IsSubquotient (N.normalizedInflationFunctor.obj U) V →
      Representations.IsSubquotient Z (N.stage.induced N.degree V)

include hc hi hj in
theorem recover_subquotient (V : Representations.{0} N.parabolicPair) (hV : N.NormalizedKernel V)
    (U : Representations.{0} L)
    (hU : Representations.IsSubquotient (N.normalizedInflationFunctor.obj U) V) :
    ∃ W : Representations.{0} L, Representations.IsSubquotient U W ∧
      Nonempty (N.normalizedInflationFunctor.obj W ≅ V) := by
  let W := N.onLevi hc j hi V
  let e := N.normalizedIso hc j hi hj V hV
  have h := hU.of_isos (Iso.refl _) e.symm
  refine ⟨W,IsActionSubquotient.to_pair hc ?_,⟨e⟩⟩
  refine (IsActionSubquotient.of_pair h).translate ?_
  intro x
  refine ⟨j x,-LinearMap.trace ℂ N.radical.V (N.radical.action (j x)),?_,?_⟩
  · intro v
    rw [N.normalized_action_trace,hj,neg_smul,add_neg_cancel_right]
    rfl
  intro v
  rw [N.normalized_action_trace,hj,neg_smul,add_neg_cancel_right]
  rfl

end SectionFour.RelativeNormalizedInductionData

end ClassicalFPP
