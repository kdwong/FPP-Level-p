import AlgebraicFPP.Symplectic.MovingCoordinates
import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourZeroSignFibreMultiplicity
import ClassicalFPP.SectionFourZeroMovingAction

/-! The moving evaluated action for the prescribed finite sign character in the
minimal symplectic principal series. -/

noncomputable section

open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical BigOperators

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxErrors 1
set_option maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
set_option allowUnsafeReducibility true in
attribute [local reducible] originalNativeCompactWeightData

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section GenericEvaluation

variable {r : ℕ} {B l : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing l] [LieAlgebra ℂ l] {T : GKCoordinates B l} [T.Presentation]
  (N : OrdinaryInduction.ZeroFinePrincipalData r T) (Z : Representations.{0} T)
  (ν : Module.Dual ℂ (Fin r → ℂ))

/-- Evaluation of the specified normalized principal module at the identity. -/
def zeroPrincipalEvaluation :=
  N.induction.parameterEvaluation (originalSymplecticCartanPair r).preservesBracket
    (N.split.character ν) Z

/-- The compact coaction of that same principal module. -/
@[instance_reducible] def zeroPrincipalCompactCoaction :=
  (N.principal Z ν).coaction

end GenericEvaluation

/-- The change of evaluated action on the prescribed sign copy is
the moving diagonal functional times the exterior coordinate. -/
abbrev zeroExterior_exists_moving_evaluated_action_sub {n k : ℕ} (hk : k ≤ n + 1)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ ((if i.val < k then 1 else 0 : ℤ) : ℂ))))
    (S : Set.powersetCard (Fin (n + 1)) k) :=
  (originalSymplecticCartanPair (n + 1)).ordinary_moving_coordinates
    (M := zeroSignCartanPair (n + 1)) (originalZeroFinePrincipalData (n + 1)).induction
    (originalZeroFinePrincipalData (n + 1)).split (centralSubsetSignModule S.val)
    (zeroSignRestriction (n + 1)) rfl (compactCoordinateAlgebraicPointsSeparate (n + 1))
    zeroSplitParabolic_tangent_sum zeroSplitParabolic_tangent_disjoint δ.action
    zeroMovingLineDirection zeroMovingLineEvaluation
    (fun E Y ↦ by rw [zeroMovingLineDirection, LinearMap.sum_apply]; rfl)
    zeroMovingLineEvaluation_compact_zero
    (centralNativeCompactExterior (n + 1) k)
    (((Pi.basisFun ℂ (Fin (n + 1))).exteriorPower k).coord S)
    (zeroExterior_exists_inducingHom_coordinate hk δ hδ S)

end ClassicalFPP.SectionFour
