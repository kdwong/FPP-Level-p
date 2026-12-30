import AlgebraicFPP.OrdinaryEvaluationTrace
import AlgebraicFPP.NormalizedEvaluationIntegral
import AlgebraicFPP.CompactRealization

/-! The positive invariant compact integral at parameter zero. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

open ClassicalFPP.CompactMultiplicity ClassicalFPP.ABPTV ClassicalFPP.RationalComodule
set_option maxRecDepth 5000
variable {A₀ B O T g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

local notation "N" => J.data.outer
local notation "p" => J.data.outer.parabolicData.parabolic
local notation "Γ" => P.pairCoordinatesConjugation C.realAdjoint
local notation "χ₀" => J.data.outerSplit.character 0

variable (Z : Representations.{0} J.leviPair) (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ)
    (hskew : ∀ (U : G.levi) (Y : g₀), U.val = (1 : ℂ) ⊗ₜ[ℝ] Y → ∀ v w,
      b (Z.action U v) w + b v (Z.action U w) = 0)

variable (K : CompactRealization A₀)

local notation "κ" => K.complexPoints
local notation "ι₀" => TensorProduct.mk ℝ ℂ g₀ 1

include hskew in
/-- A positive inducing form on which the real Levi algebra acts by
skew-adjoint operators gives the positive invariant integral on the
ordinary induction at the origin. -/
theorem hasPositiveEvaluationForm_of_levi
    (hs : b.IsSymm) (hb : ∀ v ≠ 0, 0 < (b v v).re) :
    (N).HasPositiveEvaluationForm P.preservesBracket Z (κ) (ι₀) (χ₀) := by
  have hp (k : K.K) : (Γ).coordinate.point ((κ) k) = (κ) k :=
    complexificationConjugation_fixed_realPoint (K.point k).ofConv
  have hspan : (p).toSubmodule ⊔ P.pairCoordinates.inclusion.range.toSubmodule = ⊤ := by
    change (p).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤
    rw [P.range_eq_fixed]
    exact J.outerParabolic_sup_compact
  obtain ⟨t⟩ := J.outer_trace_coordinates
  refine (N).hasPositiveEvaluationForm_of_unimodular_levi (Γ) P.preservesBracket (χ₀) Z
    (κ) K.regular K.separating hp (ι₀) ?_ hspan t J.outerProjection_surjective
    (outerLevi_trace_zero (G := G)) J.outerParabolic_conjugate ?_ b
    (J.outerProjection_skew Z b hskew) hs hb
  · intro Y
    change complexificationConjugation g₀ ((1 : ℂ) ⊗ₜ[ℝ] Y) = (1 : ℂ) ⊗ₜ[ℝ] Y
    rw [complexificationConjugation_tmul, map_one]
  · intro Y
    rw [J.data.outerSplit.differential]
    rfl

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
