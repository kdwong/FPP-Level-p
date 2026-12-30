import SharedGK.Modules.Basic

/-! Lifting by real and imaginary parts. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor


open scoped ComplexConjugate

/-- A linear image containing the real vectors in a conjugation-stable
subspace contains the subspace itself. The coordinate forms need not be
linearly independent. -/
theorem lift_of_real_evaluations {V W ι : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (U : Submodule ℂ V) (f : W →ₗ[ℂ] V) (v : ι → Module.Dual ℂ V)
    (h : ∀ x ∈ U, (∀ a, ∃ y : ℝ, v a x = (y : ℂ)) → ∃ b, f b = x)
    (x z : V) (hx : x ∈ U) (hz : z ∈ U)
    (he : ∀ a, v a z = conj (v a x)) : ∃ b, f b = x := by
  have h₁ : ∀ a, ∃ y : ℝ, v a (x + z) = (y:ℂ) := by
    intro a
    apply Complex.conj_eq_iff_real.mp
    rw [map_add,he,map_add,Complex.conj_conj,add_comm]
  have h₂ : ∀ a, ∃ y : ℝ, v a (Complex.I • (x - z)) = (y:ℂ) := by
    intro a
    apply Complex.conj_eq_iff_real.mp
    rw [map_smul,map_sub,he,smul_eq_mul,map_mul,Complex.conj_I,map_sub,
      Complex.conj_conj,neg_mul,← mul_neg,neg_sub]
  obtain ⟨u,hu⟩ := h _ (U.add_mem hx hz) h₁
  obtain ⟨w,hw⟩ := h _ (U.smul_mem Complex.I (U.sub_mem hx hz)) h₂
  refine ⟨(2:ℂ)⁻¹ • (u - Complex.I • w),?_⟩
  rw [map_smul,map_sub,map_smul,hu,hw,smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add]
  rw [show x + z + (x - z) = (2:ℂ) • x by rw [two_smul]; abel]
  exact inv_smul_smul₀ (by norm_num) x

end ClassicalFPP.CompactFactor
