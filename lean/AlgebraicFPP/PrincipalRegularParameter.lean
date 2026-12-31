import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalDualAxes
import AlgebraicFPP.RegularSplitData
import AlgebraicFPP.PlaneKillingParameter

/-! The real split parameter in quotient coordinates. -/
noncomputable section
set_option Elab.async false
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.OrdinaryGrading
open SectionSeven SectionSeven.SignedOrder
open RationalComodule TauCeti.Comodule ABPTV OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 169000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g) (H : ℂ ⊗[ℝ] g)
local notation "G" => ℂ ⊗[ℝ] g
local notation "θ" => complexificationLieEquiv P.theta

local notation "B" => rationalStabilizerCoordinate P.adjoint H
local notation "u" => rationalStabilizerRestriction P.adjoint H
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer H

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]


local notation "M" => splitLevi P H

variable [P.pairCoordinates.Presentation] {c : ℕ} (E : IsFlag.DualAxes P (rationalStabilizerRestriction P.adjoint H) (OrdinaryInduction.SRV.elementCentralizer H) (Fin c))
    (ν : Module.Dual ℂ (Fin c → ℂ))

def axisParameter : Module.Dual ℂ (splitQuotient M) :=
  splitFunctional P H (ν.comp E.coordinates) (fun x ↦ by
    rw [LinearMap.comp_apply,E.compact x,map_zero])

variable (K : CompactRealization A) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
  (hr : complexificationConjugation g H = H)
  (hp : complexificationLieEquiv P.theta H = -H)
  [(splitLevi P H).Presentation]
  (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hc : C.positiveElement.val = H)
local notation "N" => splitInduction P H K hP hr hp


theorem axis_parameter_apply (X : (N).parabolicData.parabolic) :
    axisParameter P H E ν ((regularSplitData P H K hP hr hp C hc).projection X) =
      ν (E.coordinates X.val) := by
  have h : ∀ Y, (ν.comp E.coordinates) ⁅H,Y⁆ = 0 := by
    intro Y
    rw [LinearMap.comp_apply,show E.coordinates ⁅H,Y⁆ = 0 from
      E.bracket ⟨H,lie_self H⟩ Y,map_zero]
  exact (splitFunctional_projection P H K hP hr hp C hc (ν.comp E.coordinates)
    (fun x ↦ by rw [LinearMap.comp_apply,E.compact x,map_zero]) h X).symm

#print axioms axis_parameter_apply
end ClassicalFPP.OrdinaryGrading
