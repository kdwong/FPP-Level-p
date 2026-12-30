import ClassicalFPP.SectionNineRows

/-! Transfer on a complex factor. The intermediate partition is the
coordinatewise minimum, even when the two-column bound is an equality. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 440000
namespace ClassicalFPP.SectionNine
namespace Rows
variable {n N : ℕ} {μ τ ξ : Fin n → ℕ} {i j : Fin n}

theorem column_le {a : ℕ} (h : ∀ i, a ≤ τ i → a ≤ μ i) : column τ a ≤ column μ a := by
  apply Finset.card_le_card
  exact fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,h i (Finset.mem_filter.mp hi).2⟩

theorem column_eq {a : ℕ} (h : ∀ i, a ≤ τ i ↔ a ≤ μ i) : column τ a = column μ a :=
  le_antisymm (column_le fun i ↦ (h i).mp) (column_le fun i ↦ (h i).mpr)

namespace Block
variable (h : Block μ i j)

include h in
theorem distinct : move μ i j ≠ μ := by
  intro he
  have := congrFun he i
  simp [move] at this

include h in
theorem supports (b : 2 ≤ μ j) :
    column (move μ i j) 1 = column μ 1 ∧
    column (meet μ (move μ i j)) 1 = column μ 1 ∧
    column (move μ i j) 2 ≤ column μ 2 := by
  have hi : 2 ≤ μ i := h.same.symm ▸ b
  refine ⟨column_eq fun k ↦ ?_,column_eq fun k ↦ ?_,column_le fun k ↦ ?_⟩
  all_goals simp only [meet,move]; split_ifs <;> subst_vars <;> omega

include h in
theorem orthogonal (hN : Admissible N μ) (b : 2 ≤ μ j) :
    TwoBoxes N μ (move μ i j) (meet μ (move μ i j)) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.supports b
  refine ⟨hN,⟨h.dominant,?_⟩,h.distinct,meet_anti h.order h.dominant,
    h.interlace.1,h.interlace.2,?_,?_⟩
  · rw [h₁]
    exact (Nat.add_le_add_left h₃ _).trans hN.2
  · rw [h.lengths.1,h.lengths.2]
  exact fun _ _ _ ↦ ⟨h₂,fun k _ ↦ meet_entry _ _ k⟩

include h in
theorem weight_sum : ∑ k, move μ i j k = ∑ k, μ k := by
  have h₁ (k) : move μ i j k + (if k = j then 1 else 0) = μ k + (if k = i then 1 else 0) := by
    have := h.lt
    have hp := h.positive
    unfold move
    split_ifs <;> subst_vars <;> omega
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ ↦ h₁ k)
  simpa [Finset.sum_add_distrib] using he

include h in
theorem all_positive (b : 2 ≤ μ j) (hp : ∀ k, 0 < μ k) (k) :
    0 < move μ i j k := by
  have := hp k
  unfold move
  split_ifs <;> subst_vars <;> omega

end Block
end Rows
end ClassicalFPP.SectionNine
