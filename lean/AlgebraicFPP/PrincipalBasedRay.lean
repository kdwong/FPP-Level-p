import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalRayCoordinates
import AlgebraicFPP.PrincipalRegularParameter

/-! Equality of the ordinary families in the two split coordinate systems. -/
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

variable (K : CompactRealization A) [PreconnectedSpace K.K] (hP : P.AdjointDefinedOverReal)
  (hr : complexificationConjugation g H = H)
  (hp : complexificationLieEquiv P.theta H = -H)
  [(splitLevi P H).Presentation]
  (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hc : C.positiveElement.val = H)
local notation "N" => splitInduction P H K hP hr hp



open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700

theorem based_ray
    (W : Representations.{0} (splitLevi P H)) (ξ : Module.Dual ℂ (Fin c → ℂ))
    (ζ : Module.Dual ℂ (ℂ ⊗[ℝ] g)) (hk : ∀ x : P.k, ζ x.val = 0)
    (he : ξ.comp E.coordinates = ζ)
    (F : PlaneFlags P (splitLevi P H) (Fin c → ℂ) c) (q : Grade c)
    (hF : F.flag q = (N))
    (hpr : ∀ X, (F.split q).projection X = E.coordinates X.val) :
    ordinaryRay N W (splitLine N (regularSplitData P H K hP hr hp C hc)
      (axisParameter P H E ν) (splitFunctional P H ζ hk)) =
      fun t ↦ F.member W ν ξ t q := by
  subst ζ
  exact ray_in_coordinates W (axisParameter P H E ν) (axisParameter P H E ξ)
    (regularSplitData P H K hP hr hp C hc) (F.split q) ν ξ hF.symm
    (ν.comp E.coordinates) (ξ.comp E.coordinates)
    (axis_parameter_apply P H E ν K hP hr hp C hc)
    (axis_parameter_apply P H E ξ K hP hr hp C hc)
    (fun X ↦ congrArg ν (hpr X)) (fun X ↦ congrArg ξ (hpr X))

#print axioms based_ray
end ClassicalFPP.OrdinaryGrading
