import ClassicalFPP.WeaklyGoodRealization

/-! Evaluation of the radical half-sum at a Cartan element. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

variable {A g B : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A g} (Q : ProperThetaStableParabolic P B)

theorem twice_rhoU_apply (x : Q.C.h) :
    (2 : ℂ) * Q.rhoU x =
      ∑ γ : Q.C.h.root, if 0 < (γ.val Q.grading).re then γ.val x else 0 := by
  unfold rhoU
  rw [LinearMap.smul_apply,smul_eq_mul,← mul_assoc,show (2 : ℂ) * (1/2) = 1 by norm_num,
    one_mul,LinearMap.sum_apply,Finset.sum_filter]
  rfl

end ClassicalFPP.ProperThetaStableParabolic
