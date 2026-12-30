import SharedGK.Modules.Basic

/-! Comparison of the scales on the roots of one unitary summand. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace ClassicalFPP.ComponentMetric

variable {I U : Type}

/-- If every coordinate difference is a positive multiple of the
corresponding linear functional, one common multiplier suffices.
Only the existence of a vector supported at a single index is needed. -/
theorem common_scale (f k : U → I → ℝ)
    (ht : ∀ i : I, ∃ x : U, f x i = 1 ∧ ∀ j, i ≠ j → f x j = 0)
    (hr : ∀ i j, i ≠ j → ∃ c : ℝ, 0 < c ∧
      ∀ x, k x i - k x j = c * (f x i - f x j)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x i j, k x i - k x j = c * (f x i - f x j) := by
  cases subsingleton_or_nontrivial I with
  | inl h =>
    exact ⟨1,one_pos,fun x i j ↦ by rw [h.elim i j,sub_self,sub_self,mul_zero]⟩
  | inr h =>
    obtain ⟨a,b,hab⟩ := h
    obtain ⟨c,hc,h₀⟩ := hr a b hab
    obtain ⟨v,hv,hv'⟩ := ht a
    have h₁ (i : I) (x : U) : k x a - k x i = c * (f x a - f x i) := by
      by_cases hai : a = i
      · rw [hai,sub_self,sub_self,mul_zero]
      obtain ⟨d,_,hd⟩ := hr a i hai
      have hbi : k v b = k v i := by
        by_cases he : b = i
        · rw [he]
        obtain ⟨e,_,hₑ⟩ := hr b i he
        apply sub_eq_zero.mp
        rw [hₑ,hv' _ hab,hv' _ hai,sub_self,mul_zero]
      have h₂ := h₀ v
      rw [hbi,hd,hv,hv' _ hab,hv' _ hai,sub_zero,mul_one,mul_one] at h₂
      rw [hd,h₂]
    exact ⟨c,hc,fun x i j ↦ by linear_combination h₁ j x - h₁ i x⟩

variable [Fintype I]

theorem sum_of_differences (r k d : I → ℝ) (c : ℝ)
    (h : ∀ i j, k i - k j = c * (r i - r j)) (hd : ∑ i, d i = 0) :
    ∑ i, d i * k i = c * ∑ i, d i * r i := by
  cases isEmpty_or_nonempty I with
  | inl h => simp
  | inr h =>
    obtain ⟨a⟩ := h
    have e (i : I) : d i * k i = c * (d i * r i) + d i * (k a - c * r a) := by
      linear_combination d i * h i a
    simp only [e,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hd,
      zero_mul,add_zero]

end ClassicalFPP.ComponentMetric
