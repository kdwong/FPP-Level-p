import ClassicalFPP.SectionNineSignedRows

/-! The intermediate row after reflection is the minimum of the signed
rows. At the last place it is the negative of the larger unsigned entry. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 440000
namespace ClassicalFPP.SectionNine
namespace Rows

variable {n : ℕ} {μ τ : Fin (n+1) → ℕ} {i j : Fin (n+1)}

def reflectedMeet (μ τ : Fin (n+1) → ℕ) (a : Fin (n+1)) : ℤ :=
  min (negative μ a) (negative τ a)

theorem reflected_below (h : Horizontal μ (meet μ τ)) (a b) (hab : a < b) :
    |negative μ b| ≤ reflectedMeet μ τ a := by
  have ha : a ≠ Fin.last n := ne_of_lt (lt_of_lt_of_le hab (Fin.le_last b))
  have he : |negative μ b| = (μ b : ℤ) := by
    unfold negative
    split <;> simp [abs_of_nonneg (Int.natCast_nonneg _)]
  rw [he]
  simp only [reflectedMeet, negative, if_neg ha]
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (h.2 a b hab)
  exact le_min (Int.ofNat_le.mpr h₁) (Int.ofNat_le.mpr h₂)

theorem reflected_count (μ τ : Fin (n+1) → ℕ) :
    (∑ a, (negative μ a - reflectedMeet μ τ a)) +
        ∑ a, (negative τ a - reflectedMeet μ τ a) =
    (∑ a, (plusRows μ a - plusRows (meet μ τ) a)) +
        ∑ a, (plusRows τ a - plusRows (meet μ τ) a) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  unfold reflectedMeet negative plusRows meet
  split <;> omega

theorem Block.reflected (h : Block μ i j) :
    SignedTwoBoxes (negative μ) (negative (move μ i j)) (reflectedMeet μ (move μ i j)) := by
  let τ := move μ i j
  have hb := reflected_below h.interlace.1
  have hc (a b) (hab : a < b) : |negative τ b| ≤ reflectedMeet μ τ a := by
    have he : meet μ τ = meet τ μ := funext fun _ ↦ min_comm _ _
    have hh : Horizontal τ (meet μ τ) := h.interlace.2
    rw [he] at hh
    simpa only [reflectedMeet, min_comm (negative τ a)] using reflected_below hh a b hab
  refine ⟨negative_dominant h.order,negative_dominant h.dominant,?_,
    ⟨fun _ ↦ min_le_left _ _,fun a b hab ↦ (le_abs_self _).trans (hb a b hab)⟩,
    ⟨fun _ ↦ min_le_right _ _,fun a b hab ↦ (le_abs_self _).trans (hc a b hab)⟩,?_,?_⟩
  · intro a b hab
    unfold reflectedMeet
    rcases le_total (negative μ b) (negative τ b) with he | he
    · rw [min_eq_left he]
      exact hb a b hab
    rw [min_eq_right he]
    exact hc a b hab
  · exact (reflected_count _ _).trans h.signed.count
  exact min_choice _ _

end Rows
end ClassicalFPP.SectionNine
