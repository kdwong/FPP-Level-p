import AlgebraicFPP.ExponentLabels
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Absolute exponents on the real lines of the orthogonal parameter. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace ClassicalFPP.SectionSix

variable {J : Type*} [Fintype J]

/-- One place in the zero-content subspace can belong to the fixed
compact string. In that case at least one parameter there vanishes. -/
theorem assign_line_exponents (c v : J → ℝ) (I : Type*) [Fintype I]
    (bound : (∑ j, if c j = 0 then (1 : ℕ) else 0) ≤ Fintype.card I + 1)
    (fixed : Fintype.card I < (∑ j, if c j = 0 then (1 : ℕ) else 0) →
      ∃ j, c j = 0 ∧ v j = 0) :
    ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧ ∀ g : ℝ → ℕ, g 0 = 0 →
      (∑ i, g (x i)) = ∑ j, if c j = 0 then g |v j| else 0 := by
  let p (j : J) := c j = 0 ∧ v j ≠ 0
  have hle (j : J) : (if p j then (1 : ℕ) else 0) ≤ if c j = 0 then 1 else 0 := by
    by_cases h : c j = 0 <;> by_cases hv : v j = 0 <;> simp [p,h,hv]
  have hcard : (∑ j, if p j then (1 : ℕ) else 0) ≤ Fintype.card I := by
    by_cases h : (∑ j, if c j = 0 then (1 : ℕ) else 0) ≤ Fintype.card I
    · exact (Finset.sum_le_sum (fun j _ ↦ hle j)).trans h
    obtain ⟨k,hk,hv⟩ := fixed (lt_of_not_ge h)
    have hlt : (∑ j, if p j then (1 : ℕ) else 0) <
        ∑ j, if c j = 0 then (1 : ℕ) else 0 :=
      Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨k, Finset.mem_univ k, by simp [p,hk,hv]⟩
    omega
  have hm (z : ℝ) :
      (∑ j, if p j then (if (0 : ℝ) = z then (1 : ℕ) else 0) else 0) ≤
        ∑ _ : I, if (0 : ℝ) = z then (1 : ℕ) else 0 := by
    by_cases h : 0 = z
    · simpa only [if_pos h, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using hcard
    simp [h]
  obtain ⟨x,hx,he⟩ := assign_exponents (fun _ : J ↦ 0) (fun j ↦ |v j|) p
    (fun _ _ ↦ abs_nonneg _) (fun _ : I ↦ 0) hm
  refine ⟨x,hx,fun g hg ↦ (he (fun _ t ↦ g t) (fun _ ↦ hg)).trans ?_⟩
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : v j = 0 <;> simp [p, h, hg]

end ClassicalFPP.SectionSix
