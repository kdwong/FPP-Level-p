import AlgebraicFPP.OrdinaryLeviTrace
import AlgebraicFPP.CompactRealization
import ClassicalFPP.RationalCompactForms

/-! Positive forms on ordinary inducing representations. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

open ClassicalFPP.RationalComodule ClassicalFPP.ABPTV WithConv
set_option maxRecDepth 5000
variable {A₀ B O T g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

variable (Z : Representations.{0} J.leviPair)

/-- A positive Hermitian form for which the original real Levi
algebra acts by skew-adjoint operators. -/
def HasPositiveInducingForm : Prop :=
  ∃ b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ,
    (∀ (u : G.levi) (Y : g₀), u.val = (1 : ℂ) ⊗ₜ[ℝ] Y → ∀ v w,
      b (Z.action u v) w + b v (Z.action u w) = 0) ∧
    b.IsSymm ∧ ∀ v ≠ 0, 0 < (b v v).re

/-- It suffices to check skew-adjointness on the projections of
the real parabolic. The projection is the identity on the Levi. -/
theorem hasPositiveInducingForm_of_parabolic
    (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ)
    (hs : b.IsSymm) (hp : ∀ v ≠ 0, 0 < (b v v).re)
    (h : ∀ Y : J.outerRealParabolic,
      let X : J.data.outer.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
      let U := J.data.outer.parabolicData.projection X
      ∀ v w, b (Z.action U v) w + b v (Z.action U w) = 0) :
    J.HasPositiveInducingForm Z := by
  refine ⟨b, ?_, hs, hp⟩
  intro u Y hu v w
  have hy : (1 : ℂ) ⊗ₜ[ℝ] Y ∈ J.data.outer.parabolicData.parabolic :=
    by rw [← hu]; exact J.levi_le_outer u.property
  let Y' : J.outerRealParabolic := ⟨Y, hy⟩
  let X : J.data.outer.parabolicData.parabolic := ⟨(1 : ℂ) ⊗ₜ[ℝ] Y, hy⟩
  have he : X = LieSubalgebra.inclusion J.levi_le_outer u := Subtype.ext hu.symm
  have hp' : J.data.outer.parabolicData.projection X = u :=
    (congrArg J.data.outer.parabolicData.projection he).trans (J.outer_retraction u)
  have h' := h Y' v w
  change b (Z.action (J.data.outer.parabolicData.projection X) v) w +
    b v (Z.action (J.data.outer.parabolicData.projection X) w) = 0 at h'
  rw [hp'] at h'
  exact h'

/-- A finite dimensional inducing representation on which each
real Levi element acts by a purely imaginary scalar admits a
positive inducing form. -/
theorem hasPositiveInducingForm_of_imaginary_scalars
    [FiniteDimensional ℂ Z.V] (K : CompactRealization A₀)
    (h : ∀ (u : G.levi) (Y : g₀), u.val = (1 : ℂ) ⊗ₜ[ℝ] Y →
      ∃ z : ℂ, conj z + z = 0 ∧ ∀ v, Z.action u v = z • v) :
    J.HasPositiveInducingForm Z := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  let ε : K.K →* WithConv (O →ₐ[ℂ] ℂ) := 1
  obtain ⟨b, hs, _, hp⟩ := exists_positive_invariant_form_of_compactPoints ε
    (fun _ ↦ continuous_const) Z.coaction
  refine ⟨b, ?_, hs, hp⟩
  intro u Y hu v w
  obtain ⟨z, hz, ha⟩ := h u Y hu
  rw [ha v, ha w, map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
  change conj z * b v w + z * b v w = 0
  rw [← add_mul, hz, zero_mul]

theorem hasPositiveInducingForm_of_trivial_action
    [FiniteDimensional ℂ Z.V] (K : CompactRealization A₀)
    (h : ∀ u v, Z.action u v = 0) : J.HasPositiveInducingForm Z := by
  apply J.hasPositiveInducingForm_of_imaginary_scalars Z K
  intro u Y _
  exact ⟨0, by simp, fun v ↦ (h u v).trans (zero_smul ℂ v).symm⟩

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
