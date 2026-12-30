import ClassicalFPP.OrdinaryOuterRealParabolic
import ClassicalFPP.CartanEigenspaces

/-! Tangent sum and compact multiplicity one for the ordinary induction of SR-V. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

universe u
variable {A₀ B O T g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "p" => J.data.outer.parabolicData.parabolic

local notation "θ" => complexificationLieEquiv P.theta

/-- The compact tangent algebra and the outer parabolic always span.
The split grading has real spectrum and the Cartan involution exchanges
the two nonzero opposite eigenspaces. -/
theorem outerParabolic_sup_compact :
    (p).toSubmodule ⊔ P.k.toSubmodule = ⊤ := by
  obtain ⟨Y, hY⟩ := J.ordinaryGrading_real
  let H := J.ordinaryGrading
  have hθ : complexificationLieEquiv P.theta H.val = -H.val := by
    rw [← G.theta_include, J.ordinaryGrading_noncompact]
    rfl
  have hYθ : P.theta Y = -Y := by
    have h : (1 : ℂ) ⊗ₜ[ℝ] P.theta Y = (1 : ℂ) ⊗ₜ[ℝ] (-Y) := by
      simpa only [H, hY, complexificationLieEquiv_tmul, TensorProduct.tmul_neg] using hθ
    simpa only [complexificationPart_tmul, show Complex.reLm 1 = 1 from rfl, one_smul] using
      congrArg (complexificationPart Complex.reLm) h
  have hi : Function.Involutive θ := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul c X => simp only [complexificationLieEquiv_tmul, P.isCartan.1 X]
  have hk : P.k.toSubmodule = Module.End.eigenspace (θ).toLinearMap 1 := by
    ext x
    rw [Module.End.mem_eigenspace_iff, one_smul]
    exact SectionSix.cartan_compact_iff_complexTheta_fixed P x
  rw [J.outerParabolic_eq_nonnegativeAdjoint, hk]
  apply nonnegativeAdjoint_sup_fixed_eq_top θ hi H.val hθ
  rw [show H.val = (1 : ℂ) ⊗ₜ[ℝ] Y from hY]
  exact P.split_adjoint_real_eigenspaces_eq_top Y hYθ

/-- The original real tangent spaces also span the real Lie algebra. -/
theorem outerRealParabolic_surjective :
    Function.Surjective (J.outerRealParabolic.incl.toLinearMap.coprod P.kReal.incl.toLinearMap) :=
  J.outerRealParabolic_tangent_sum J.outerParabolic_sup_compact

/-- A compact type occurring once in the inducing restriction occurs
once in every ordinary induction obtained by varying the split parameter. -/
theorem outerMultiplicityOne (Z : Representations.{u} J.leviPair)
    {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U)
    (hm : CartanPair.InducingMultiplicityOne J.leviPair
      J.data.outer.parabolicData.compact.coordinate Z c) :
    J.HasOuterCompactMultiplicityOne Z c :=
  J.hasOuterCompactMultiplicityOne_of_inducing ρX.separates J.outerParabolic_sup_compact
    _ rfl Z c hm

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
