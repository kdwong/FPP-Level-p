import SharedGK.Modules.Basic

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

open LieAlgebra
open scoped ComplexConjugate

namespace CompactWeightData

variable {I V W : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] (j : W →ₗ[ℂ] V)
  (γ : V →+ V) (hc : ∀ (z : ℂ) (x : V), γ (z • x) = conj z • γ x)
  (b : Module.Basis I ℂ W) (hb : ∀ i, γ (j (b i)) = -j (b i))

include hc hb in
theorem conjugate_basis_sum (a : I → ℂ) :
    γ (j (∑ i, a i • b i)) = j (-(∑ i, conj (a i) • b i)) := by
  simp only [map_sum,map_smul,map_neg,hc,hb,smul_neg,Finset.sum_neg_distrib]

include hc hb in
theorem conjugate_of_imaginary_basis (x : W) : ∃ y : W, j y = γ (j x) :=
  ⟨_,(conjugate_basis_sum j γ hc b hb (fun i ↦ b.repr x i)).symm.trans
    (congrArg (fun z ↦ γ (j z)) (b.sum_repr x))⟩

include hc hb in
/-- In a purely imaginary orthogonal basis of common squared length r,
the dual Hermitian norm is the ordinary coordinate norm divided by r. -/
theorem norm_of_imaginary_basis [DecidableEq I]
    (B : LinearMap.BilinForm ℂ V) (r : ℝ) (hr : 0 < r)
    (hB : ∀ i k, B (j (b i)) (j (b k)) = if i = k then (r : ℂ) else 0)
    (μ : Module.Dual ℂ W) :
    ∃ H : W, (∀ T : W, μ T = B (j H) (j T)) ∧
      (∑ i, conj (μ (b i)) * μ (b i)).re = -r * (B (j H) (γ (j H))).re := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let a : I → ℂ := fun i ↦ μ (b i) / (r : ℂ)
  let H := ∑ i, a i • b i
  have he : μ = (B (j H)).comp j := by
    apply b.ext
    intro k
    simp only [H,LinearMap.comp_apply,map_sum,map_smul,LinearMap.sum_apply,
      LinearMap.smul_apply,hB,smul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,if_true]
    exact (div_mul_cancel₀ _ hr').symm
  have hμ (T : W) : μ T = B (j H) (j T) := LinearMap.congr_fun he T
  refine ⟨H,hμ,?_⟩
  have hval : B (j H) (γ (j H)) = -(∑ i, conj (μ (b i)) * μ (b i)) / (r : ℂ) := by
    rw [show γ (j H) = _ from conjugate_basis_sum j γ hc b hb a,← hμ,map_neg,
      map_sum,neg_div,Finset.sum_div]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
    simp only [a,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div]
  have hcancel : -(r : ℂ) * B (j H) (γ (j H)) = ∑ i, conj (μ (b i)) * μ (b i) := by
    rw [hval,neg_div,neg_mul_neg,mul_div_cancel₀ _ hr']
  exact (congrArg Complex.re hcancel).symm.trans (by simp)

end CompactWeightData
end ClassicalFPP
