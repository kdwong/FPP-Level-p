import AlgebraicFPP.OrdinaryLeviTrace

/-! Skew-adjointness on conjugate parabolic directions. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

open ClassicalFPP.CompactMultiplicity
set_option maxRecDepth 5000
variable {A₀ B O T g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

local notation "p" => J.data.outer.parabolicData.parabolic
local notation "π₀" => J.data.outer.parabolicData.projection
local notation "Γ" => P.pairCoordinatesConjugation C.realAdjoint
local notation "σ" => complexificationConjugation g₀

variable (Z : Representations.{0} J.leviPair) (b : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ)
    (hskew : ∀ (U : G.levi) (Y : g₀), U.val = (1 : ℂ) ⊗ₜ[ℝ] Y → ∀ v w,
      b (Z.action U v) w + b v (Z.action U w) = 0)

include hskew in
/-- The skew-adjointness of real Levi tangents gives the corresponding
identity for every pair of conjugate parabolic directions. -/
theorem outerProjection_skew (U V : p) (hc : (Γ).lie U.val = V.val) (v w : Z.V) :
    b (Z.action ((π₀) V) v) w + b v (Z.action ((π₀) U) w) = 0 := by
  let i : J.outerRealParabolic → p := fun Y ↦ ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.val, Y.property⟩
  have hs (Y : J.outerRealParabolic) :
      b (Z.action ((π₀) (i Y)) v) w + b v (Z.action ((π₀) (i Y)) w) = 0 := by
    obtain ⟨Y₀, hY₀⟩ := J.outerProjection_exists_real Y
    exact hskew _ Y₀ hY₀ v w
  have hu : U.val ∈ complexifiedLieSubalgebra J.outerRealParabolic := by
    rw [J.outerRealParabolic_complexification]
    exact U.property
  have hparts := (mem_complexifiedLieSubalgebra_iff _ _).mp hu
  let Y : J.outerRealParabolic := ⟨_, hparts.1⟩
  let W : J.outerRealParabolic := ⟨_, hparts.2⟩
  have he : U.val = (1 : ℂ) ⊗ₜ[ℝ] Y.val + Complex.I ⊗ₜ[ℝ] W.val :=
    complexification_eq_parts _
  have hu' : U = i Y + Complex.I • i W := by
    apply Subtype.ext
    change U.val = (1 : ℂ) ⊗ₜ[ℝ] Y.val + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] W.val)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact he
  have hv' : V = i Y - Complex.I • i W := by
    apply Subtype.ext
    change (σ) U.val = V.val at hc
    change V.val = (1 : ℂ) ⊗ₜ[ℝ] Y.val - Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] W.val)
    rw [← hc, he, map_add, complexificationConjugation_tmul, map_one,
      complexificationConjugation_tmul, Complex.conj_I, TensorProduct.neg_tmul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one, sub_eq_add_neg]
  rw [hu', hv']
  simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, map_smulₛₗ, Complex.conj_I, RingHom.id_apply, smul_eq_mul]
  linear_combination hs Y + Complex.I * hs W

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
