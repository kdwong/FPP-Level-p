import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleRegular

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
open Finset
variable {K J : Type} [Group K] [Group J] (F : ComplexAffineGroup J)
  (q : K × ℂˣ →* J) {n : ℕ} {ζ : ℂˣ}

variable (G : ComplexAffineGroup K)

/-- Descent through the finite common center. Here the powers of the
determinant on the extension have scalar degrees divisible by n. -/
theorem quotient_of_determinant [NeZero n] (hζ : IsPrimitiveRoot ζ n)
    (hq : Function.Surjective q)
    (hr : ∀ b : F.Coord, ∃ c, ∀ k, G.point k c = F.point (q (k,1)) b)
    (hs : ∀ c : G.Coord, ∃ b, ∀ k, F.point (q (k,1)) b = G.point k c)
    (hz : ∃ z : K, q (z,1) = q (1,ζ))
    (hd : ∀ r : ℤ, ∃ b : F.Coord, ∀ k t, F.point (q (k,t)) b = (((t ^ n) ^ r : ℂˣ) : ℂ))
    (hgen : ∀ b, b ∈ Submodule.span ℂ {x | Homogeneous F q x}) :
    Quotient G F q := by
  refine ⟨hq,hr,?_⟩
  intro a c f hf
  obtain ⟨b,hb⟩ := hs c
  obtain ⟨z,hz⟩ := hz
  choose v hv using hq
  let u (j : J) := (v j).2
  have hu : ∀ r : ℤ, ∃ b : F.Coord, ∀ j, F.point j b = (((u j ^ n) ^ r : ℂˣ) : ℂ) := by
    intro r
    obtain ⟨x,hx⟩ := hd r
    refine ⟨x,fun j ↦ ?_⟩
    exact (congrArg (fun l ↦ F.point l x) (hv j).symm).trans (hx _ _)
  obtain ⟨B,hB⟩ := traceValue_regular F q a u hζ hu b (hgen b)
  have hlift (j : J) (i : ℕ) : ∃ k : K, q (k,u j * ζ ^ i) = j := by
    refine ⟨(v j).1 * (z ^ i)⁻¹,?_⟩
    have hc : q ((z ^ i)⁻¹,ζ ^ i) = 1 := by
      rw [show ((z ^ i)⁻¹,ζ ^ i) = ((z,(1 : ℂˣ)) ^ i)⁻¹ * ((1 : K),ζ) ^ i by
        simp [Prod.pow_def],map_mul,map_inv,map_pow,map_pow,hz,inv_mul_cancel]
    rw [show ((v j).1 * (z ^ i)⁻¹,u j * ζ ^ i) = v j * ((z ^ i)⁻¹,ζ ^ i) from rfl,
      map_mul,hc,mul_one,hv]
  refine ⟨(n : ℂ)⁻¹ • B,fun j ↦ ?_⟩
  have hsummand (i : ℕ) : ((u j * ζ ^ i : ℂˣ) : ℂ) ^ a *
      F.point (j * q (1,(u j * ζ ^ i)⁻¹)) b = f j := by
    obtain ⟨k,hk⟩ := hlift j i
    have he : j * q (1,(u j * ζ ^ i)⁻¹) = q (k,1) := by
      conv_lhs => lhs; rw [← hk]
      rw [← map_mul,Prod.mk_mul_mk,mul_one,mul_inv_cancel]
    rw [he,hb,← hf,hk]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [map_smul,hB,smul_eq_mul]
  simp only [traceValue,hsummand,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hn (f j)

end ABPTV.ScalarCircle
end ClassicalFPP
