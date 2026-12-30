import ClassicalFPP.SectionEightWallHeights
import ClassicalFPP.SignedMatrixSpectrum

/-! The exceptional pair of entries at a wall of the signed chamber. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight
open SignedSpectrum
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {r : ℕ}
local notation "I" => Fin (r+1)
local notation "W" => SignedSpectrum.Index (Fin (r+1))

/-- Regular heights of the split axes. -/
def regularHeight (a : Fin r) : ℝ := ((r-a.val : ℕ) : ℝ)

theorem regularHeight_pos (a : Fin r) : 0 < regularHeight a := by
  unfold regularHeight
  exact_mod_cast Nat.sub_pos_of_lt a.isLt

theorem regularHeight_lt (a b : Fin r) : regularHeight a < regularHeight b ↔ b < a := by
  unfold regularHeight
  rw [Nat.cast_lt]
  omega

theorem regularHeight_eq (a : Fin r) : regularHeight a = (r:ℝ) - a.val :=
  Nat.cast_sub (Nat.le_of_lt a.isLt)

theorem exchangeHeight_lt (i : Fin r) (a b : I) :
    exchangeHeight i a < exchangeHeight i b ↔ mergePlane i b < mergePlane i a :=
  regularHeight_lt (mergePlane i a) (mergePlane i b)

private theorem strict_exchange (i : Fin r) (a b : I)
    (h : exchangeHeight i a < exchangeHeight i b) : regularHeight a < regularHeight b := by
  rw [exchangeHeight_lt] at h
  rw [regularHeight_lt]
  unfold mergePlane at h
  have he : i.succ.val = i.castSucc.val + 1 := rfl
  split_ifs at h <;> omega

private theorem strict_regular (i : Fin r) (a b : I)
    (h : regularHeight a < regularHeight b) :
    exchangeHeight i a < exchangeHeight i b ∨ a = i.succ ∧ b = i.castSucc := by
  rw [regularHeight_lt] at h
  rw [exchangeHeight_lt]
  unfold mergePlane
  have he : i.succ.val = i.castSucc.val + 1 := rfl
  split_ifs <;> omega

/-- Replacing the two successive heights by their smaller value
does not reverse the order of any two signed weights. -/
theorem exchange_lt_regular (i : Fin r) (a b : W)
    (h : value (exchangeHeight i) a < value (exchangeHeight i) b) :
    value regularHeight a < value regularHeight b := by
  rcases a with _|(a|a) <;> rcases b with _|(b|b) <;> simp only [value] at h ⊢
  · exact h
  · exact regularHeight_pos b
  · exact ((not_lt_of_ge (neg_nonpos.mpr (exchangeHeight_pos i b).le)) h).elim
  · exact ((not_lt_of_ge (exchangeHeight_pos i a).le) h).elim
  · exact strict_exchange i a b h
  · exact ((not_lt_of_ge (le_trans (neg_nonpos.mpr (exchangeHeight_pos i b).le)
      (exchangeHeight_pos i a).le)) h).elim
  · exact neg_neg_of_pos (regularHeight_pos a)
  · exact lt_trans (neg_neg_of_pos (regularHeight_pos a)) (regularHeight_pos b)
  exact neg_lt_neg (strict_exchange i b a (neg_lt_neg_iff.mp h))

/-- The two strict comparisons lost on the wall are dual under
interchange of the signs. -/
theorem regular_lt_exchange (i : Fin r) (a b : W)
    (h : value regularHeight a < value regularHeight b) :
    value (exchangeHeight i) a < value (exchangeHeight i) b ∨
      a = pos i.succ ∧ b = pos i.castSucc ∨ a = neg i.castSucc ∧ b = neg i.succ := by
  rcases a with _|(a|a) <;> rcases b with _|(b|b) <;> simp only [value] at h ⊢
  · exact Or.inl h
  · exact Or.inl (exchangeHeight_pos i b)
  · exact ((not_lt_of_ge (neg_nonpos.mpr (regularHeight_pos b).le)) h).elim
  · exact ((not_lt_of_ge (regularHeight_pos a).le) h).elim
  · rcases strict_regular i a b h with ht|⟨rfl,rfl⟩
    · exact Or.inl ht
    exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · exact ((not_lt_of_ge (le_trans (neg_nonpos.mpr (regularHeight_pos b).le)
      (regularHeight_pos a).le)) h).elim
  · exact Or.inl (neg_neg_of_pos (exchangeHeight_pos i a))
  · exact Or.inl (lt_trans (neg_neg_of_pos (exchangeHeight_pos i a)) (exchangeHeight_pos i b))
  rcases strict_regular i b a (neg_lt_neg_iff.mp h) with ht|⟨rfl,rfl⟩
  · exact Or.inl (neg_lt_neg ht)
  exact Or.inr (Or.inr ⟨rfl,rfl⟩)

end ClassicalFPP.SectionEight
