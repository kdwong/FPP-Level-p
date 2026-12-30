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
open Finset
variable {K J : Type} [Group K] [Group J] (F : ComplexAffineGroup J)
  (q : K × ℂˣ →* J) {n : ℕ} {ζ : ℂˣ}

/-- A function of pure scalar weight, allowing negative exponents. -/
def Homogeneous (b : F.Coord) : Prop :=
  ∃ m : ℤ, ∀ j t, F.point (j * q (1,t)) b = ((t ^ m : ℂˣ) : ℂ) * F.point j b

/-- The unnormalized projection onto the scalar degree a, evaluated
using an arbitrary choice of representatives of the central quotient. -/
def traceValue (n a : ℕ) (ζ : ℂˣ) (u : J → ℂˣ) (b : F.Coord) (j : J) : ℂ :=
  ∑ i ∈ range n, ((u j * ζ ^ i : ℂˣ) : ℂ) ^ a *
    F.point (j * q (1,(u j * ζ ^ i)⁻¹)) b

theorem traceValue_regular (a : ℕ) (u : J → ℂˣ) (hζ : IsPrimitiveRoot ζ n)
    (hu : ∀ r : ℤ, ∃ b : F.Coord, ∀ j, F.point j b = (((u j ^ n) ^ r : ℂˣ) : ℂ))
    (b : F.Coord) (hb : b ∈ Submodule.span ℂ {x | Homogeneous F q x}) :
    F.Regular (traceValue F q n a ζ u b) := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m,hm⟩ := hx
    let d := (a : ℤ) - m
    let S := ∑ i ∈ range n, ((ζ ^ d : ℂˣ) : ℂ) ^ i
    have e (j : J) : traceValue F q n a ζ u x j =
        S * (((u j ^ d : ℂˣ) : ℂ) * F.point j x) := by
      unfold traceValue
      simp only [hm]
      exact scalar_mean (n := n) a m ζ (u j) _
    by_cases he : (n : ℤ) ∣ d
    · obtain ⟨r,hr⟩ := he
      obtain ⟨b,hb⟩ := hu r
      refine ⟨S • (b * x),fun j ↦ ?_⟩
      rw [e,map_smul,map_mul,hb,hr,zpow_mul,zpow_natCast,smul_eq_mul]
    · refine ⟨0,fun j ↦ ?_⟩
      rw [e,show S = 0 from sum_vanishes hζ d he,zero_mul,map_zero]
  | zero =>
    exact ⟨0,fun j ↦ by simp [traceValue]⟩
  | add x y _ _ hx hy =>
    obtain ⟨b,hb⟩ := hx
    obtain ⟨c,hc⟩ := hy
    refine ⟨b + c,fun j ↦ ?_⟩
    rw [map_add,hb,hc]
    simp only [traceValue,map_add,mul_add,Finset.sum_add_distrib]
  | smul z x _ hx =>
    obtain ⟨b,hb⟩ := hx
    refine ⟨z • b,fun j ↦ ?_⟩
    rw [map_smul,hb]
    simp only [traceValue,map_smul,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

end ABPTV.ScalarCircle
end ClassicalFPP
