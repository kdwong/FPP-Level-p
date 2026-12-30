import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleMean

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle
variable {K J : Type} [Group K] [Group J]
  (G : ComplexAffineGroup K) (F : ComplexAffineGroup J)
  (q : K × ℂˣ →* J)

/-- The central subgroup in the kernel of multiplication is generated
by a primitive n-th root and its inverse on the two factors. -/
theorem cyclic_kernel {n : ℕ} [NeZero n] {ζ : ℂˣ} (hζ : IsPrimitiveRoot ζ n)
    (det : J →* ℂˣ) (hd : ∀ k t, det (q (k,t)) = t ^ n)
    (hi : Function.Injective (fun k ↦ q (k,1)))
    (hk : ∀ j, det j = 1 → ∃ k, q (k,1) = j) :
    ∃ z : K, q (z,1) = q (1,ζ) ∧ (∀ k, z * k = k * z) ∧ z ^ n = 1 ∧
      ∀ (k : K) (t : ℂˣ), q (k,t) = 1 → ∃ i : ℕ, k = z ^ i ∧
        (t : ℂ) * (ζ : ℂ) ^ i = 1 := by
  obtain ⟨z,hz⟩ := hk (q (1,ζ)) ((hd 1 ζ).trans hζ.pow_eq_one)
  have hmul (k l : K) : q (k*l,1) = q (k,1) * q (l,1) := by
    rw [← map_mul]
    simp
  have hzpow (i : ℕ) : q (z^i,1) = q (1,ζ^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,pow_succ,hmul,ih,hz,← map_mul]
      simp
  refine ⟨z,hz,?_,?_,?_⟩
  · intro k
    apply hi
    change q (z*k,1) = q (k*z,1)
    rw [hmul,hmul,hz,← map_mul,← map_mul]
    simp
  · apply hi
    change q (z^n,1) = q (1,1)
    rw [hzpow,hζ.pow_eq_one]
  · intro k t he
    have ht : t ^ n = 1 := by rw [← hd k t,he,map_one]
    obtain ⟨i,_,hi'⟩ := hζ.eq_pow_of_mem_rootsOfUnity
      ((mem_rootsOfUnity' n t⁻¹).mpr (congrArg Units.val
        (show (t⁻¹)^n = 1 by rw [inv_pow,ht,inv_one])))
    refine ⟨i,hi ?_,?_⟩
    · change q (k,1) = q (z^i,1)
      rw [hzpow,hi']
      have hx : (k,(1 : ℂˣ)) = (k,t) * (1,t⁻¹) := by simp
      rw [hx,map_mul,he,one_mul]
    · rw [← Units.val_pow_eq_pow_val,hi',← Units.val_mul,mul_inv_cancel,Units.val_one]

end ABPTV.ScalarCircle
end ClassicalFPP
