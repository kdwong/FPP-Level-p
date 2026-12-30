import ClassicalFPP.SectionNineDirections

/-! The row insertions. The doubled shift uses the gap of two above
the first empty row. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeBD
open Rows TypeC
variable {n : ℕ} {a b : Fin n → ℝ} {μ : Fin n → ℕ} {i j : Fin n}
variable {odd : Bool} {v r : Fin n → ℝ} {m : ℕ}


theorem test_sum (hi : Starts μ i) (hj : Starts μ j)
    (hd : i = j → ∀ k, k < i → μ i + 2 ≤ μ k) (h : Root odd μ r m) :
    Test (axis i + axis j) r m := by
  cases h with
  | diff p q hpq =>
    apply Test.flip _ _ _ {q}
    have hm : 0 ≤ ((μ p - μ q : ℕ) : ℝ) := by positivity
    have h₁ : i = q → (1 : ℝ) ≤ ((μ p - μ q : ℕ) : ℝ) := by
      rintro rfl
      exact_mod_cast Nat.sub_pos_of_lt (hi p hpq)
    have h₂ : j = q → (1 : ℝ) ≤ ((μ p - μ q : ℕ) : ℝ) := by
      rintro rfl
      exact_mod_cast Nat.sub_pos_of_lt (hj p hpq)
    have h₃ : i = q → j = q → (2 : ℝ) ≤ ((μ p - μ q : ℕ) : ℝ) := by
      intro e f
      subst q
      subst j
      have := hd rfl p hpq
      exact_mod_cast (show 2 ≤ μ p - μ i by omega)
    simp only [sub_dotProduct,add_dotProduct,axis_dot,Set.mem_singleton_iff,
      if_neg hpq.ne, if_true]
    split_ifs with e f f
    · linarith [h₃ e f]
    · linarith [h₁ e]
    · linarith [h₂ f]
    linarith
  | sum p q _ =>
    apply Test.ones
    rw [add_dotProduct,add_dotProduct,axis_dot,axis_dot,axis_dot,axis_dot]
    linarith [Nat.cast_nonneg (α := ℝ) (μ p + μ q)]
  | short p _ =>
    apply Test.ones
    rw [add_dotProduct,axis_dot,axis_dot,axis_dot]
    linarith [Nat.cast_nonneg (α := ℝ) (2 * μ p)]

theorem test_single (hi : Starts μ i) (hp : ∀ k, 0 < μ k) (h : Root odd μ r m) :
    Test (axis i) r m := by
  cases h with
  | diff p q hpq =>
    apply Test.flip _ _ _ {q}
    simp only [sub_dotProduct,axis_dot, Set.mem_singleton_iff,if_neg hpq.ne, if_true]
    split_ifs with he
    · subst q
      have ht : 1 ≤ ((μ p - μ i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt (hi p hpq)
      linarith
    linarith [Nat.cast_nonneg (α := ℝ) (μ p - μ q)]
  | sum p q _ =>
    apply Test.ones
    rw [add_dotProduct,axis_dot,axis_dot,axis_dot]
    linarith [Nat.cast_nonneg (α := ℝ) (μ p + μ q)]
  | short p _ =>
    apply Test.ones
    simp only [axis_dot,Nat.cast_mul,Nat.cast_ofNat]
    linarith [show (1 : ℝ) ≤ μ p by exact_mod_cast hp p]

theorem Shift.test (hv : Shift odd μ v) (h : Root odd μ r m) : Test v r m := by
  cases hv with
  | diff _ _ he hi hj hp => exact test_diff he hi hj hp h
  | sum _ _ _ hi hj hd => exact test_sum hi hj hd h
  | single _ _ hi hp => exact test_single hi hp h

end TypeBD
end ClassicalFPP.SectionNine
