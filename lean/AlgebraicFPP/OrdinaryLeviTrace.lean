import AlgebraicFPP.OrdinaryTangentSum
import AlgebraicFPP.RealParabolicTrace
import ClassicalFPP.OrdinaryRealLeviProjection
import ClassicalFPP.GoodRangeUnitaryReflection

/-! Unimodularity of the ordinary Levi and reality of the parabolic. -/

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

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "p" => J.data.outer.parabolicData.parabolic
local notation "π₀" => J.data.outer.parabolicData.projection
local notation "σ" => complexificationConjugation g₀
local notation "α₀" => (1 : ℂ) ⊗ₜ[ℝ] G.realSplit
local notation "Γ" => P.pairCoordinatesConjugation C.realAdjoint

/-- The ordinary Levi is the centralizer of a real split element.
Stability under both conjugation and the Cartan involution implies
vanishing of its adjoint trace. -/
theorem outerLevi_trace_zero (Y : G.levi) :
    LinearMap.trace ℂ G.levi (ad ℂ G.levi Y) = 0 := by
  refine trace_ad_eq_zero_of_cartan_stable P G.levi ?_ ?_ Y
  · intro X hX
    change ⁅(α₀), X⁆ = 0 at hX
    have h := congrArg (σ) hX
    rw [(σ).map_lie, complexificationConjugation_tmul, map_one, map_zero] at h
    exact h
  · intro X hX
    change ⁅(α₀), X⁆ = 0 at hX
    have h := congrArg (complexificationLieEquiv P.theta) hX
    rw [LieEquiv.map_lie, complexificationLieEquiv_tmul, G.split_noncompact,
      TensorProduct.tmul_neg, neg_lie, map_zero, neg_eq_zero] at h
    exact h

theorem outerProjection_surjective : Function.Surjective (π₀) :=
  fun x ↦ ⟨LieSubalgebra.inclusion J.levi_le_outer x, J.outer_retraction x⟩

private theorem real_ordinary_grading :
    (σ) J.ordinaryGrading.val = J.ordinaryGrading.val := by
  obtain ⟨Y, hY⟩ := J.ordinaryGrading_real
  rw [hY, complexificationConjugation_tmul, map_one]

/-- Real conjugation preserves the actual parabolic used for
normalized ordinary induction. -/
theorem outerParabolic_conjugate (Y : g) (hY : Y ∈ p) : (Γ).lie Y ∈ p := by
  rw [J.outerParabolic_eq_nonnegativeAdjoint] at hY ⊢
  exact CartanPair.real_nonnegative J.ordinaryGrading.val J.real_ordinary_grading Y hY

/-- The parabolic and compact directions decompose the infinitesimal
action with divergence equal to the parabolic adjoint trace. -/
theorem outer_trace_coordinates : Nonempty (TraceCoordinates P.pairCoordinates (p)) := by
  have hs := J.outerParabolic_sup_compact
  rw [J.outerParabolic_eq_nonnegativeAdjoint] at hs ⊢
  exact P.ordinary_trace_coordinates J.ordinaryGrading.val J.real_ordinary_grading
    (Γ) (fun _ ↦ rfl) hs

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
