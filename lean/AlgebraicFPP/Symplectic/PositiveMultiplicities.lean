import SharedGK.Modules.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Multiplicities in the two rows and their union. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SymplecticSum

variable {I : Type*} [Fintype I]

def lower (c : I → ℝ) (t : ℝ) : ℕ := (Finset.univ.filter fun j ↦ c j < t).card
def equal (c : I → ℝ) (t : ℝ) : ℕ := (Finset.univ.filter fun j ↦ c j = t).card

theorem lower_sum {J : Type*} [Fintype J] (c : I ⊕ J → ℝ) (t : ℝ) :
    lower c t = lower (c ∘ Sum.inl) t + lower (c ∘ Sum.inr) t := by
  simpa only [lower, Finset.sum_boole, Nat.cast_id,Function.comp_apply] using
    Fintype.sum_sum_type (fun j ↦ if c j < t then (1 : ℕ) else 0)

theorem equal_sum {J : Type*} [Fintype J] (c : I ⊕ J → ℝ) (t : ℝ) :
    equal c t = equal (c ∘ Sum.inl) t + equal (c ∘ Sum.inr) t := by
  simpa only [equal, Finset.sum_boole, Nat.cast_id,Function.comp_apply] using
    Fintype.sum_sum_type (fun j ↦ if c j = t then (1 : ℕ) else 0)

end ClassicalFPP.SymplecticSum
