import ClassicalFPP.ComplexRankOneRows
import Mathlib.Tactic.LinearCombination

/-! The two logarithmic derivatives before transport by a compact element. -/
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

variable [Fintype ι] {L} {X S Z : g}

theorem InPositive.parabolic (h : L.InPositive X) (hs : L.Commutes (S-A))
    (hz : Z ∈ nonnegativeAdjointSubalgebra S) :
    B ⁅X,F⁆ Z = B X Z - B F X * B F Z := by
  obtain ⟨h₀,_,h₁⟩ := hs.defects_zero hz
  rw [L.defect_eq] at h₀
  have he (i : ι) : B (P i) Z = B (L.ep i) Z :=
    sub_eq_zero.mp ((L.upDefect_eq Z i).symm.trans (h₁ i))
  rw [h.bracket,h.eval]
  simp only [he]
  linear_combination (B F X) * h₀

theorem InNegative.parabolic (h : L.InNegative X) (hs : L.Commutes (S-A))
    (hz : Z ∈ nonnegativeAdjointSubalgebra S) :
    B ⁅E,X⁆ Z = B E X * B E Z - B X Z := by
  obtain ⟨h₀,h₁,_⟩ := hs.defects_zero hz
  rw [L.defect_eq] at h₀
  have he (i : ι) : B (Q i) Z = -B (L.fp i) Z :=
    eq_neg_of_add_eq_zero_left ((L.downDefect_eq Z i).symm.trans (h₁ i))
  rw [h.bracket,h.eval]
  simp only [he,mul_neg,Finset.sum_neg_distrib]
  linear_combination (B E X) * h₀

theorem InPositive.correction (h : L.InPositive X) (Y : g) :
    B ⁅L.correction Y,F⁆ X = -B ⁅X,F⁆ Y + B X Y - B F X * B F Y := by
  rw [L.correction_f,h.bracket,h.eval,L.symm _ X]
  simp only [map_neg,map_add,map_smul,map_sum,smul_eq_mul,L.symm X F,
    show ∀ i, B X (L.fp i) = B (L.fp i) X from fun i ↦ L.symm _ _,L.defect_eq,L.upDefect_eq,sub_mul,Finset.sum_sub_distrib]
  have hm (i : ι) (c : ℂ) : c * B (L.fp i) X = B (L.fp i) X * c := mul_comm _ _
  simp only [hm]
  ring

theorem InNegative.correction (h : L.InNegative X) (Y : g) :
    B ⁅L.correction Y,E⁆ X = B ⁅E,X⁆ Y + B X Y - B E X * B E Y := by
  rw [L.correction_e,h.bracket,h.eval,L.symm _ X]
  simp only [map_add,map_smul,map_sum,smul_eq_mul,L.symm X E,show ∀ i, B X (L.ep i) = B (L.ep i) X from fun i ↦ L.symm _ _,
    L.defect_eq,L.downDefect_eq,add_mul,Finset.sum_add_distrib]
  have hm (i : ι) (c : ℂ) : c * B (L.ep i) X = B (L.ep i) X * c := mul_comm _ _
  simp only [hm]
  ring

end ComplexRankOne
end ClassicalFPP
