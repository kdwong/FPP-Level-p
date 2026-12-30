import ClassicalFPP.ComplexRankOneDivergence
import Mathlib.Tactic.LinearCombination

/-! The compact character in the last restricted reflection. -/
noncomputable section
open LieAlgebra
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

namespace ComplexRankOne
variable {g ι : Type} [LieRing g] [LieAlgebra ℂ g] (L : ComplexRankOne g ι)
local notation "E" => L.e
local notation "F" => L.f
local notation "H" => L.coroot
local notation "A" => L.axis
local notation "B" => L.form
local notation "P" i:arg => L.down i
local notation "Q" i:arg => L.up i

theorem form_e_rotation (j : Directions ι) : B E (L.rotation j) = 0 := by
  rcases j with _|(i|i)
  · rw [rotation,circle,map_smul,coroot,L.invariant,lie_self,map_zero,LinearMap.zero_apply,
      smul_zero]
  · rw [rotation,down,L.invariant,L.commute_e,map_zero,LinearMap.zero_apply]
  rw [rotation,up,L.invariant,lie_self,map_zero,LinearMap.zero_apply]

theorem form_f_rotation (j : Directions ι) : B F (L.rotation j) = 0 := by
  rcases j with _|(i|i)
  · rw [rotation,circle,map_smul,coroot,← lie_skew E F,map_neg,L.invariant,lie_self,map_zero,
      LinearMap.zero_apply,neg_zero,smul_zero]
  · rw [rotation,down,← lie_skew (L.ep i) F,map_neg,L.invariant,lie_self,map_zero,
      LinearMap.zero_apply,neg_zero]
  rw [rotation,up,← lie_skew E (L.fp i),map_neg,L.invariant,L.commute_f,map_zero,
    LinearMap.zero_apply,neg_zero]

theorem form_h_circle : B H L.circle = 1 := by
  rw [coroot,← L.invariant,← lie_skew F L.circle,L.circle_f,neg_neg,L.pair]

theorem form_h_down (i : ι) : B H (P i) = 0 := by
  rw [coroot,← L.invariant,← lie_skew F (P i),show ⁅P i,F⁆ = 0 from L.vanish_f i,
    neg_zero,map_zero]

theorem form_h_up (i : ι) : B H (Q i) = 0 := by
  rw [coroot,← lie_skew E F,map_neg,LinearMap.neg_apply,← L.invariant,
    ← lie_skew E (Q i),show ⁅Q i,E⁆ = 0 from L.vanish_e i,neg_zero,map_zero,neg_zero]

variable [Fintype ι]

theorem form_h_correction (Y : g) : B H (L.correction Y) = L.defect Y := by
  simp only [L.correction_sum,map_add,map_sum,map_smul,L.form_h_circle,L.form_h_up,
    L.form_h_down,mul_zero,Finset.sum_const_zero,add_zero,smul_eq_mul,mul_one]

/-- The half-sum of the positive restricted roots evaluated on the
split axis is $1+\#\iota$. -/
def exponent (η : Module.Dual ℂ g) (t x : ℝ) (Y : g) : ℂ :=
  η Y + ((x:ℂ) + ((Fintype.card ι:ℂ)+1)/2) * (B E Y + B F Y) - t * B H Y

/-- The compact character cancels its contribution to the compact
correction. The remaining terms give the two polar exponents. -/
theorem corrected_exponent (η : Module.Dual ℂ g) (t x : ℝ) (Y : g) :
    L.exponent η t x (Y - L.correction Y) +
      ∑ j, L.coefficient j Y * η (L.rotation j) =
    η Y + ((x:ℂ) + ((Fintype.card ι:ℂ)+1)/2) * (B E Y + B F Y) +
      t * (B F Y - B E Y) := by
  have he : B E (L.correction Y) = 0 := by
    simp only [L.correction_apply,map_sum,map_smul,L.form_e_rotation,smul_zero,
      Finset.sum_const_zero]
  have hf : B F (L.correction Y) = 0 := by
    simp only [L.correction_apply,map_sum,map_smul,L.form_f_rotation,smul_zero,
      Finset.sum_const_zero]
  have hm : η (L.correction Y) = ∑ j, L.coefficient j Y * η (L.rotation j) := by
    simp only [L.correction_apply,map_sum,map_smul,smul_eq_mul]
  rw [exponent,map_sub,map_sub,map_sub,map_sub,he,hf,L.form_h_correction,L.defect_eq,hm]
  ring

end ComplexRankOne
end ClassicalFPP
