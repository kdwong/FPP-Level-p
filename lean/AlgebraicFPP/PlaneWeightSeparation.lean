import SharedGK.Modules.Basic
import AlgebraicFPP.RealPlaneTensorBasis

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
open Module

variable {n : ℕ}

/-- Joint circle weight of the tensor basis of the oriented real planes. -/
def frequency (d : Fin n → ℕ) (u : PlaneSigns n × (Fin n → ℕ)) (i : Fin n) : ℂ :=
  u.1.val i * ((d i : ℂ) + 2 * u.2 i)

private theorem sign_cases {s : ℂ} (h : s * s = 1) : s = 1 ∨ s = -1 := by
  have he : (s - 1) * (s + 1) = 0 := by linear_combination h
  exact (mul_eq_zero.mp he).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

/-- The absolute value and orientation are determined by a nonzero circle weight. -/
theorem recover_sign {k a b : ℕ} (hk : 0 < k) {s t : ℂ}
    (hs : s*s = 1) (ht : t*t = 1)
    (he : s * ((k : ℂ) + 2*a) = t * ((k : ℂ) + 2*b)) : s = t ∧ a = b := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hm := congrArg Complex.re he
  have hab : (a : ℝ) = b ∧ s = t := by
    rcases sign_cases hs with rfl|rfl <;> rcases sign_cases ht with rfl|rfl <;>
      norm_num [Complex.mul_re] at hm ⊢ <;> linarith
  exact ⟨hab.2,by exact_mod_cast hab.1⟩

theorem frequency_injective {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) :
    Function.Injective (frequency d) := by
  intro u v h
  have hi (i : Fin n) := recover_sign (a := u.2 i) (b := v.2 i) (hd i)
    (u.1.property i) (v.1.property i) (congrFun h i)
  exact Prod.ext (Subtype.ext (funext fun i ↦ (hi i).1)) (funext fun i ↦ (hi i).2)

/-- A root step of size two can reverse a sign only at the two
weights of absolute value one. -/
theorem root_step_exception {k a b : ℕ} (hk : 0 < k) {s t r : ℂ}
    (hs : s*s = 1) (ht : t*t = 1) (hr : r*r = 1)
    (he : t * ((k : ℂ) + 2*b) = s * ((k : ℂ) + 2*a) + 2*r)
    (hne : s ≠ t) : k = 1 ∧ s * ((k : ℂ) + 2*a) = -r := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk.ne'
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hm := congrArg Complex.re he
  have hh : (k : ℝ) = 1 ∧ (a : ℝ) = 0 ∧ s = -r := by
    rcases sign_cases hs with rfl|rfl <;> rcases sign_cases ht with rfl|rfl <;>
      rcases sign_cases hr with rfl|rfl <;> first
        | exact False.elim (hne rfl)
        | (norm_num [Complex.mul_re] at hm; refine ⟨?_,?_,?_⟩ <;> first | norm_num; done | linarith | exfalso; linarith)
  have hk1 : k = 1 := by exact_mod_cast hh.1
  have ha0 : a = 0 := by exact_mod_cast hh.2.1
  exact ⟨hk1,by simp [hk1,ha0,hh.2.2]⟩

end ClassicalFPP.SectionNine.TypeBD.Matrices.PlaneSigns
