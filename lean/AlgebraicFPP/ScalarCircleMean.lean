import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import SharedGK.Modules.Basic
import AlgebraicFPP.ScalarCircleRational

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

variable {n : ℕ} {ζ : ℂˣ}

/-- The sum of a nontrivial character of the common cyclic subgroup
vanishes. The exponent may be negative. -/
theorem sum_vanishes (hζ : IsPrimitiveRoot ζ n) (b : ℤ) (h : ¬ (n : ℤ) ∣ b) :
    ∑ i ∈ range n, ((ζ ^ b : ℂˣ) : ℂ) ^ i = 0 := by
  have hne : (1 : ℂ) - ((ζ ^ b : ℂˣ) : ℂ) ≠ 0 := by
    intro he
    exact h ((hζ.zpow_eq_one_iff_dvd b).mp (Units.ext (sub_eq_zero.mp he).symm))
  have he : (ζ ^ b) ^ n = 1 := by
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,hζ.pow_eq_one,one_zpow]
  apply (mul_eq_zero.mp _).resolve_left hne
  rw [mul_neg_geom_sum,← Units.val_pow_eq_pow_val,he,Units.val_one,sub_self]

/-- Averaging the scalar degree a against a Laurent monomial of
degree m extracts the congruence class of a modulo n. -/
theorem scalar_mean (a : ℕ) (m : ℤ) (ζ t : ℂˣ) (c : ℂ) :
    ∑ i ∈ range n, ((t * ζ ^ i : ℂˣ) : ℂ) ^ a *
        ((((t * ζ ^ i)⁻¹ ^ m : ℂˣ) : ℂ) * c) =
    (∑ i ∈ range n, ((ζ ^ ((a : ℤ) - m) : ℂˣ) : ℂ) ^ i) *
      (((t ^ ((a : ℤ) - m) : ℂˣ) : ℂ) * c) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc,← mul_assoc,← Units.val_pow_eq_pow_val,
    ← Units.val_pow_eq_pow_val,← Units.val_mul,← Units.val_mul]
  apply congrArg (· * c)
  congr 1
  rw [inv_zpow,← zpow_natCast,← zpow_sub,mul_zpow]
  rw [← zpow_natCast,← zpow_mul,mul_comm (i : ℤ),zpow_mul,zpow_natCast,mul_comm]

end ABPTV.ScalarCircle
end ClassicalFPP
