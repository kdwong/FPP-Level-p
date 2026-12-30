import AlgebraicFPP.ReductiveInductionData
import ClassicalFPP.RelativeProjectionTrace
import ClassicalFPP.OrdinaryHalfDensityFromTrace

/-! Modular normalization for a split grading with unimodular Levi. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.ReductiveGrading
open RationalComodule TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing l] [LieAlgebra ℂ l] [FiniteDimensional ℂ l]
    (O : GKCoordinates B l) (S : O.Presentation)
    (H : l) (hH : O.adjoint.coact H = H ⊗ₜ[ℂ] (1 : B))

local notation "q" => nonnegativeAdjointSubalgebra H
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer H
local notation "Q" => parabolicPair O S H hH
local notation "M" => leviPair O S H hH
variable (hA : (⨆ z : ℂ, (LieAlgebra.ad ℂ l H).eigenspace z) = ⊤)
  (hreal : ∀ z : ℂ, ∀ x : l, x ≠ 0 → ⁅H,x⁆ = z • x → z.im = 0)
local notation "pr" => adjointGradingLeviProjection H hA hreal
local notation "N" => adjointGradingRadical H
variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {P : GKCoordinates A l} [P.Presentation] (r : GKCoordinates.CompactRestriction P O)

variable [T₀ : (leviPair O S H hH).Presentation]

local notation "D" => relative O S H hH hA hreal r

variable (hZ : ∀ Y : OrdinaryInduction.SRV.elementCentralizer H,
    LinearMap.trace ℂ _ (ad ℂ _ Y) = 0)

include hZ in
/-- For a unimodular Levi the adjoint trace on the parabolic is precisely
the trace on its nilradical. -/
theorem radical_trace (X : q) :
    LinearMap.trace ℂ (D).radical.V ((D).radical.action X) =
      LinearMap.trace ℂ (q) (ad ℂ (q) X) := by
  let s : (Z) →ₗ[ℂ] (q) :=
    (LieSubalgebra.inclusion (adjointCentralizer_le_nonnegative H)).toLinearMap
  have hs : ∀ y, (D).projection (s y) = y :=
    adjointGradingLeviProjection_left H hA hreal
  have he := (D).trace_ad_eq_radical_add_levi s hs X
  rw [hZ,add_zero] at he
  exact he.symm

variable (hQ : ∀ v : AlgebraicGroupLieAlgebra ℂ B,
    LinearMap.trace ℂ _ (ad ℂ _ ((parabolicPair O S H hH).inclusion v)) = 0)

/-- The positive half-density with trivial compact part. -/
def normalized : OrdinaryInduction.NormalizedData P (M) := by
  apply OrdinaryInduction.normalizedDataOfTraceZero (D)
  intro v
  exact (radical_trace O S H hH hA hreal r hZ ((Q).inclusion v)).trans (hQ v)

theorem normalized_parabolic :
    (normalized O S H hH hA hreal r hZ hQ).parabolicData.parabolic = (q) := rfl

theorem normalized_halfTrace (X : q) :
    (normalized O S H hH hA hreal r hZ hQ).halfDensity.differential X =
      (1 / 2 : ℂ) * LinearMap.trace ℂ (q) (ad ℂ (q) X) := by
  exact ((normalized O S H hH hA hreal r hZ hQ).halfTrace X).trans
    (congrArg ((1 / 2 : ℂ) * ·) (radical_trace O S H hH hA hreal r hZ X))

end ClassicalFPP.ReductiveGrading
