import SharedGK.Modules.Basic
import AlgebraicFPP.RealPlaneProductSign
import AlgebraicFPP.RealPlaneTensorLie

noncomputable section
open scoped Classical TensorProduct
open ClassicalFPP.SectionFour.RealPlane
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  (e : Module.Basis (Fin n → Bool × ℕ) ℂ V)

/-- The compact action on the tensor of discrete planes. For each
initial orientation the image lies entirely in the orientation given
by multiplication by the determinants of the plane factors. -/
theorem compact_tensor_mem (s : PlaneSigns n) (a : Fin n → ℕ)
    (r : Fin n → planeOrthogonalCoordinateAlgebra →ₐ[ℂ] ℂ)
    (hr : ∏ i, r i planeOrthogonalGenericMatrix.det = 1)
    (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (c : ℂ) :
    (∑ t : Fin n → Bool, (c * ∏ i, r i (planeOrthogonalPowerCoefficient
        (d i) (t i) (tensorIndex n (s,a) i).1)) • e (fun i ↦ (t i,a i))) ∈
      Submodule.span ℂ (Set.range fun b ↦ signedBasis e
        (changeOrientation (determinants r hr) s,b)) := by
  apply Submodule.sum_mem
  intro t _
  by_cases ht : ∏ i, r i (planeOrthogonalPowerCoefficient
      (d i) (t i) (tensorIndex n (s,a) i).1) = 0
  · rw [ht,mul_zero,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨a,?_⟩
  change signedBasis e (changeOrientation (determinants r hr) s,a) = _
  rw [signedBasis_apply]
  apply congrArg e
  funext i
  refine Prod.ext (same_sign ?_) rfl
  have hi := tensor_orientation r d hd t (fun j ↦ (tensorIndex n (s,a) j).1) ht i
  rw [sign_tensorIndex] at hi
  rw [sign_tensorIndex,hi]
  rfl

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
