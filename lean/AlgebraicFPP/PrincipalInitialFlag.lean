import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCommonLevi
import AlgebraicFPP.OrdinarySplitInduction

/-! The distinguished member of a family of associated parabolics. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.OrdinaryGrading
open OrdinaryInduction RationalComodule TauCeti.Comodule SectionSix ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 196000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) (H : ℂ ⊗[ℝ] g)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

variable (K : CompactRealization A) (hP : P.AdjointDefinedOverReal)
  (hr : complexificationConjugation g H = H)

variable (hp : complexificationLieEquiv P.theta H = -H)
  [P.pairCoordinates.Presentation] [(splitLevi P H).Presentation]
local notation "N" => splitInduction P H K hP hr hp

theorem initial_flag :
    IsFlag P (rationalStabilizerRestriction P.adjoint H) H (N) := by
  refine ⟨rfl,parabolic P H K hP hr hp,compact_coordinate P H K hP hr hp,?_,
    projection_difference P H K hP hr hp,positive_radical P H K hP hr hp,?_,?_⟩
  · intro x hx
    exact congrArg (fun z : SRV.elementCentralizer H ↦ z.val)
      (projection_fixed P H K hP hr hp ⟨x.val,hx⟩)
  · rw [show P.inclusion.range = P.k from P.range_eq_fixed]
    exact split_induction_sum P H K hP hr hp
  · intro x hx
    change x.val ∈ P.inclusion.range at hx
    rw [show P.inclusion.range = P.k from P.range_eq_fixed] at hx
    exact split_induction_tangent P H K hP hr hp x hx

#print axioms initial_flag
end ClassicalFPP.OrdinaryGrading
