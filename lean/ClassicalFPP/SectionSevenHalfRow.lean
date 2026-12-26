import ClassicalFPP.SectionSevenShiftCoordinates

/-! Oriented half-integral rows of an orthogonal highest weight. -/

noncomputable section
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace ClassicalFPP.SectionSeven

variable {n ε : ℕ} {x : Fin n → ℂ}

/-- A negative entry of a dominant genuine row can occur only
at the final coordinate in even dimension. -/
def SignedSpinRow (ε : ℕ) (x : Fin n → ℂ) (α : Weight n) : Prop :=
  Antitone α ∧ ∀ i, x i = (α i : ℂ) + 1/2 ∨
    (ε = 0 ∧ i.val + 1 = n ∧ x i = -((α i : ℂ) + 1/2))

/-- Choice of orientation on an even row. There is no choice to
make for the empty row or for an odd orthogonal factor. -/
def Oriented (ε : ℕ) (x : Fin n → ℂ) : Prop :=
  ε = 0 → ∀ i : Fin n, i.val + 1 = n → 0 ≤ (x i).re

theorem odd_half_signed {m : ℤ} (h : Odd m) :
    ∃ a : ℕ, (m : ℂ)/2 = (a : ℂ) + 1/2 ∨ (m : ℂ)/2 = -((a : ℂ) + 1/2) := by
  obtain ⟨k,rfl⟩ := h
  by_cases hk : 0 ≤ k
  · refine ⟨k.toNat,Or.inl ?_⟩
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hk]
    push_cast
    ring
  refine ⟨(-k-1).toNat,Or.inr ?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  ring

theorem signed_spin_row (hε : ε ≤ 1)
    (half : ∀ i, ∃ m : ℤ, Odd m ∧ x i = (m : ℂ)/2)
    (hd : ∀ i j, i < j → |(x j).re| ≤ (x i).re)
    (ho : ε = 1 → ∀ i, 0 ≤ (x i).re) :
    ∃ α, SignedSpinRow ε x α := by
  have h (i) : ∃ a : ℕ, x i = (a : ℂ) + 1/2 ∨ x i = -((a : ℂ) + 1/2) := by
    obtain ⟨m,hm,he⟩ := half i
    rw [he]
    exact odd_half_signed hm
  choose α hα using h
  have hx (i) : |(x i).re| = (α i : ℝ) + 1/2 := by
    rcases hα i with he | he
    · rw [he]
      norm_num
      positivity
    rw [he,Complex.neg_re,abs_neg]
    norm_num
    positivity
  refine ⟨α,?_,fun i ↦ ?_⟩
  · intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    have h := (hd i j hlt).trans (le_abs_self (x i).re)
    rw [hx,hx] at h
    exact Nat.cast_le (α := ℝ) |>.mp (by linarith)
  rcases hα i with he | he
  · exact Or.inl he
  have hn : (x i).re < 0 := by
    rw [he]
    norm_num
    first | positivity | linarith [Nat.cast_nonneg (α := ℝ) (α i)]
  refine Or.inr ⟨?_,?_,he⟩
  · by_contra h'
    exact hn.not_ge (ho (by omega) i)
  by_contra h'
  let j : Fin n := ⟨i.val + 1,by omega⟩
  exact hn.not_ge ((abs_nonneg _).trans (hd i j (Fin.lt_def.mpr (Nat.lt_succ_self _))))

theorem SignedSpinRow.of_oriented {α : Weight n} (h : SignedSpinRow ε x α)
    (ho : Oriented ε x) (i : Fin n) : x i = (α i : ℂ) + 1/2 := by
  rcases h.2 i with he | ⟨hε,hi,he⟩
  · exact he
  have hn := ho hε i hi
  rw [he] at hn
  norm_num at hn
  linarith [Nat.cast_nonneg (α := ℝ) (α i)]

end ClassicalFPP.SectionSeven
