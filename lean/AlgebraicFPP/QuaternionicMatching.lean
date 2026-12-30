import AlgebraicFPP.QuaternionicAngular
import AlgebraicFPP.MatchedParameter

/-! Quaternionic coordinates with an arbitrary ordering in the residual block. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta
variable {μ : Fin n → ℕ}

def matching (μ : Fin n → ℕ) (ξ : Module.Dual ℂ C.fullCartan.h) : Prop :=
  C.fullCoordinates.HasMatching μ quaternionicKind
    (fun b i ↦ if b then .inl i else .inr i) (quaternionicGrading μ) ξ

theorem angular_of_matching (hD : D.HasKillingNorm)
    (ξ : Module.Dual ℂ C.fullCartan.h) (η : C.fullCartan.DominantRealParameter)
    (hc : C.fullCartan.centralCharacter ξ = η.centralCharacter)
    (h : C.matching μ ξ) :
    ∃ u, ∃ hu : SymmetricExponents μ u,
      ∃ F : Angular P C.fullCartan (quaternionicLists hu).data,
        F.H₀ = C.grading μ ∧ F.parameter = ξ :=
  C.fullCoordinates.matched_parameter (quaternionicSpectrum μ)
    (fun _ hu ↦ quaternionicLists hu) (fun _ _ ↦ rfl)
    (fun _ hu ↦ quaternionic_distinct (quaternionicLists hu)) (C.grading μ)
    (fun _ hu ↦ C.angular hD hu) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) ξ η hc h


end Matrices
end TypeC
end ClassicalFPP.SectionNine
