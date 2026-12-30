import AlgebraicFPP.RealAngular
import AlgebraicFPP.MatchedParameter

/-! Real coordinates with arbitrary ordering of the two residual parities. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix
local notation "J" => Fin odd.toNat ⊕ Fin n ⊕ Fin n
namespace Matrices
variable (C : Matrices D n odd)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta

variable {N : ℕ} {μ : Fin N → ℕ} {u : Fin (N - column μ 2) → ℝ}
variable (hD : D.HasKillingNorm) (hn : 2 ≤ n ∨ odd = true)
  (hN : N = 2*n + odd.toNat) (hm : Rows.Admissible N μ)

def matching (ξ : Module.Dual ℂ C.fullCartan.h) : Prop :=
  C.fullCoordinates.HasMatching (realDegrees μ) realKind
    (PlaneIndices.entry hN (large_planes hN hm))
    (planeEntries (odd := odd) (angularRow (planeRow hN μ))) ξ

include hD hn in
theorem angular_of_matching
    (ξ : Module.Dual ℂ C.fullCartan.h) (η : C.fullCartan.DominantRealParameter)
    (hc : C.fullCartan.centralCharacter ξ = η.centralCharacter)
    (h : C.matching hN hm ξ) :
    ∃ u, ∃ hu : SymmetricExponents (realDegrees μ) u,
      ∃ F : Angular P C.fullCartan (realLists hN hm hu).data,
        F.H₀ = C.grading (planeRow hN μ) ∧ F.parameter = ξ :=
  C.fullCoordinates.matched_parameter (realSpectrum hN hm)
    (fun _ hu ↦ realLists hN hm hu) (fun _ _ ↦ rfl)
    (fun _ hu ↦ real_distinct (realLists hN hm hu)) (C.grading (planeRow hN μ))
    (fun _ hu ↦ C.angular hD hn hN hm hu) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) ξ η hc h


end Matrices
end TypeBD
end ClassicalFPP.SectionNine
