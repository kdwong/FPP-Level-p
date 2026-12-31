import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalBasedRay
import AlgebraicFPP.SpinInitialGrading

/-! Passage from split coordinates to the prescribed genuine principal series. -/
noncomputable section
set_option Elab.async false
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.OrdinaryGrading
open SectionSeven SectionSeven.SignedOrder
open RationalComodule TauCeti.Comodule ABPTV OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 480000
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

variable [ρP : P.pairCoordinates.Presentation] {c : ℕ} (E : IsFlag.DualAxes P (rationalStabilizerRestriction P.adjoint H) (OrdinaryInduction.SRV.elementCentralizer H) (Fin c))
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


open Langlands.LinearAlgebraicGroups Langlands.HarishChandra SectionSeven.Axes
variable {d : ℕ} {I : Finset (Fin c)} {X : HC.{0} ρP.pair}
    {μ : CompactType A} {ε δ : ℕ} {x y : Fin c → ℝ} {allowed : CompactType A → Prop}

theorem initial_spin_series
    (W : Representations.{0} (splitLevi P H))
    (J₀ : ((Fin (c+d) → ℂ) ⊗[ℂ] (Fin c → ℂ)) ≃ₗ[ℂ] P.p)
    (U : SpinPlanes (c+d) c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (ξ : Module.Dual ℂ (Fin c → ℂ))
    (he : ξ.comp E.coordinates = pairedCovector J₀ (firstAxes c d) I)
    (F : PlaneFlags P (splitLevi P H) (Fin c → ℂ) c) (q : Grade c)
    (hF : F.flag q = (N))
    (hpr : ∀ X, (F.split q).projection X = E.coordinates X.val)
    (hW : finrank ℂ W.V = 1)
    (hs : Representations.IsSubquotient (ABPTV.inCoordinates ρP X) (F.member W ν ξ origin q))
    (hh : (ε = 1 → δ = 1 → OddOpposition (P := P) K x I ε δ X μ (fun t ↦ F.member W ν ξ t q)) ∧
      SpinPositiveSeries (P := P) K U x y I μ allowed (fun t ↦ F.member W ν ξ t q)) :
    SpinPrincipalImages (I := I) H K hP hr hp J₀ C hc U X μ ε δ x y allowed := by
  have hb := based_ray P H E ν K hP hr hp C hc W ξ _
    (pairedCovector_compact J₀ (firstAxes c d) I) he F q hF hpr
  refine ⟨W,axisParameter P H E ν,hW,?_,?_⟩
  · have h := congrFun hb origin
    rw [regular_split_origin] at h
    rw [h]
    exact hs
  · dsimp only
    rw [hb]
    exact ⟨fun J hj hJ hq hu hm he hd ↦ hh.1 he hd J hj hJ hq hu hm he hd,hh.2⟩

#print axioms initial_spin_series
end ClassicalFPP.OrdinaryGrading
