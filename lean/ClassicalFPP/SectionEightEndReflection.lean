import SharedGK.Modules.Basic
import ClassicalFPP.SectionEightAdjoint
import ClassicalFPP.SectionNineBraid

/-! The end reflection on area forms. No division by the vanishing
transition coefficient is needed for the braid relation. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight
open SectionNine Signed RankOneTransition
set_option autoImplicit false
set_option maxHeartbeats 690000
variable {n : ℕ} {c x y a b : ℝ}
local notation "I" => Fin (n+1)
local notation "E" => Fin n
local notation "l" => Fin.last n

namespace PlaneOperators

/-- The exceptional scalar is used only when both parameters vanish. -/
def endScalar (c a u : ℝ) := if c + u = 0 then a else transitionRatio c u

theorem endScalar_eq (hc : 0 ≤ c) (hx : 0 ≤ x) (a : ℝ) :
    (c + x) * endScalar c a x = c - x := by
  unfold endScalar transitionRatio
  split
  · next h => rw [h,zero_mul]; linarith
  · next h => exact mul_div_cancel₀ _ h

/-- The scalar on the last plane, extended by the identity on all other planes. -/
def endMap (n : ℕ) (a : ℝ) : Module.End ℝ (Fin (n+1) → ℝ) where
  toFun f j := if j = Fin.last n then a * f j else f j
  map_add' f g := by funext j; by_cases h : j = Fin.last n <;> simp [h,mul_add]
  map_smul' u f := by funext j; by_cases h : j = Fin.last n <;> simp [h,mul_left_comm]

theorem endMap_apply (a : ℝ) (f : I → ℝ) (j : I) :
    endMap n a f j = if j = l then a * f j else f j := rfl

theorem endMap_plane (a : ℝ) : endMap n a (plane l) = a • plane l := by
  funext j
  by_cases hj : j = l <;> simp [endMap_apply,plane,hj]

theorem endMap_fixed (a : ℝ) {f : I → ℝ} (hf : f l = 0) : endMap n a f = f := by
  funext j
  by_cases hj : j = l <;> simp [endMap_apply,hj,hf]

abbrev exchangeMap (i : Fin n) (u : ℝ) := operator (pairReflection i) 2 u

theorem exchange_apply (i : E) (hx : 0 ≤ x) (f : I → ℝ) (j : I) :
    exchangeMap i x f j = (2 * f j + x * f (adjacent i j)) / (2 + x) := by
  change f (adjacent i j) + 2 / (2 + x) * (f j - f (adjacent i j)) = _
  have h : 2 + x ≠ 0 := by linarith
  field_simp
  ring

theorem exchange_other (i : E) (x : ℝ) (f : I → ℝ) (j : I)
    (hj : j ≠ i.castSucc) (hj' : j ≠ i.succ) : exchangeMap i x f j = f j := by
  change f (adjacent i j) + 2 / (2 + x) * (f j - f (adjacent i j)) = _
  rw [adjacent,Equiv.swap_apply_of_ne_of_ne hj hj',sub_self,mul_zero,add_zero]

theorem separate (i : E) (hi : i.succ ≠ l) (x b : ℝ) (f : I → ℝ) :
    exchangeMap i x (endMap n b f) = endMap n b (exchangeMap i x f) := by
  funext j
  rcases eq_or_ne j l with rfl|hj
  · rw [exchange_other _ _ _ _ (Fin.castSucc_lt_last i).ne' hi.symm,endMap_apply,
      endMap_apply,exchange_other _ _ _ _ (Fin.castSucc_lt_last i).ne' hi.symm]
  have h : adjacent i j ≠ l := by
    have ha : adjacent i l = l :=
      Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last i).ne' hi.symm
    exact fun e ↦ hj ((adjacent i).injective (e.trans ha.symm))
  rw [endMap_apply,if_neg hj]
  change endMap n b f (adjacent i j) + 2 / (2 + x) *
    (endMap n b f j - endMap n b f (adjacent i j)) = _
  rw [endMap_apply,endMap_apply,if_neg h,if_neg hj]
  rfl

/-- Equality of the two off-diagonal coefficients before normalizing. -/
private theorem reflection_identity (ha : (c+x)*a = c-x) (hb : (c+y)*b = c-y) :
    b * ((x+y) + (x-y)*a) = (x-y) + (x+y)*a := by
  linear_combination (b-1)*ha + (1-a)*hb

/-- The length-four braid relation on the entire space. The proof also
applies when the scalar on a plane of parameter zero is arbitrary. -/
theorem reflection_equation (i : E) (hi : i.succ = l)
    (hy : 0 ≤ y) (hxy : y ≤ x) (ha : (c+x)*a = c-x) (hb : (c+y)*b = c-y)
    (f : I → ℝ) :
    exchangeMap i (x-y) (endMap n a (exchangeMap i (x+y) (endMap n b f))) =
    endMap n b (exchangeMap i (x+y) (endMap n a (exchangeMap i (x-y) f))) := by
  have hd := sub_nonneg.mpr hxy
  have hs := add_nonneg (hy.trans hxy) hy
  have hd' : 0 < 2 + (x-y) := by linarith
  have hs' : 0 < 2 + (x+y) := by linarith
  have h₁ : adjacent i l = i.castSucc := by rw [← hi]; exact Equiv.swap_apply_right _ _
  have h₂ : adjacent i i.castSucc = l := (Equiv.swap_apply_left _ _).trans hi
  have hn := (Fin.castSucc_lt_last i).ne
  have he := reflection_identity ha hb
  funext j
  rcases eq_or_ne j i.castSucc with rfl|hj
  · simp only [exchange_apply i hd,exchange_apply i hs,endMap_apply,h₁,h₂,if_neg hn,if_true]
    field_simp
    linear_combination 2 * f l * he
  rcases eq_or_ne j l with rfl|hk
  · simp only [exchange_apply i hd,exchange_apply i hs,endMap_apply,h₁,h₂,if_neg hn,if_true]
    field_simp
    linear_combination -2 * f i.castSucc * he
  have hj' : j ≠ i.succ := fun h ↦ hk (h.trans hi)
  simp only [exchange_other i _ _ _ hj hj',endMap_apply,if_neg hk]

end PlaneOperators
end ClassicalFPP.SectionEight
