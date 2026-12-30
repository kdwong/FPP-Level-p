import ClassicalFPP.SectionNineMultiplicity
import Mathlib.Order.Interval.Finset.Fin

/-! The first-column complementation for the determinant twist of an
orthogonal type. Partitions of O(N) are padded to N rows. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 440000
namespace ClassicalFPP.SectionNine
namespace Rows
variable {n N : ℕ} {μ τ ξ : Fin n → ℕ} {i j : Fin n}
theorem below_column (h : Antitone μ) (k : ℕ) (a : Fin n) :
    a.val < column μ k ↔ k ≤ μ a := by
  constructor
  · intro hlt
    by_contra hbad
    have hs : Finset.univ.filter (fun b ↦ k ≤ μ b) ⊆ Finset.Iio a := by
      intro b hb
      apply Finset.mem_Iio.mpr
      exact lt_of_not_ge (fun he ↦ hbad ((Finset.mem_filter.mp hb).2.trans (h he)))
    have ht := Finset.card_le_card hs
    rw [Fin.card_Iio] at ht
    exact hlt.not_ge ht
  intro hk
  have hs : Finset.Iic a ⊆ Finset.univ.filter (fun b ↦ k ≤ μ b) :=
    fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ b,hk.trans (h (Finset.mem_Iic.mp hb))⟩
  have ht := Finset.card_le_card hs
  rw [Fin.card_Iic] at ht
  exact ht

theorem column_le_length (μ : Fin n → ℕ) (k : ℕ) : column μ k ≤ n := by
  unfold column
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem column_eq_of_below (h : Antitone μ) (k r : ℕ) (hr : r ≤ n)
    (he : ∀ a : Fin n, k ≤ μ a ↔ a.val < r) : column μ k = r := by
  have hc := column_le_length μ k
  rcases lt_trichotomy (column μ k) r with h₁|h₁|h₁
  · let a : Fin n := ⟨column μ k,by omega⟩
    exact ((lt_irrefl _) ((below_column h k a).mpr ((he a).mpr h₁))).elim
  · exact h₁
  let a : Fin n := ⟨r,by omega⟩
  exact ((lt_irrefl _) ((he a).mp ((below_column h k a).mp h₁))).elim

def complement (μ : Fin n → ℕ) (i : Fin n) :=
  if 2 ≤ μ i then μ i else if i.val < n - column μ 1 then 1 else 0

theorem two_le_one (μ : Fin n → ℕ) : column μ 2 ≤ column μ 1 := by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (by decide : 1 ≤ 2) (Finset.mem_filter.mp hi).2⟩

namespace Admissible
variable (h : Admissible n μ)
include h

theorem complement_order : Antitone (complement μ) := by
  intro a b hab
  have := h.1 hab
  unfold complement
  split_ifs <;> omega

theorem complement_column : column (complement μ) 1 = n - column μ 1 := by
  apply column_eq_of_below h.complement_order _ _ (Nat.sub_le _ _)
  intro a
  have h₂ := (below_column h.1 2 a).mpr
  have := h.2
  unfold complement
  split_ifs <;> omega

omit h in
theorem complement_two (μ : Fin n → ℕ) : column (complement μ) 2 = column μ 2 := by
  apply column_eq
  intro a
  unfold complement
  split_ifs <;> omega

theorem complemented : Admissible n (complement μ) := by
  refine ⟨h.complement_order,?_⟩
  rw [h.complement_column,complement_two]
  have hc : column μ 2 ≤ column μ 1 := two_le_one μ
  have := h.2
  omega

theorem complement_twice : complement (complement μ) = μ := by
  funext a
  have hc := column_le_length μ 1
  have he := below_column h.1 1 a
  simp only [complement, h.complement_column]
  split_ifs <;> omega

theorem exists_real_block (hroom : 2 ≤ n - (column μ 1 + column μ 2)) :
    ∃ i j, RealBlock n μ i j := by
  have hc : column μ 2 ≤ column μ 1 := two_le_one μ
  let a : Fin n := ⟨column μ 2,by omega⟩
  let b : Fin n := ⟨column μ 1,by omega⟩
  refine ⟨a,b,h.1,fun k hk ↦ (below_column h.1 2 k).mp hk,?_,
    fun k hk ↦ (below_column h.1 1 k).mp hk,?_,by omega⟩
  · exact lt_of_not_ge fun he ↦ (lt_irrefl _) ((below_column h.1 2 a).mpr he)
  have : ¬ 1 ≤ μ b := fun he ↦ (lt_irrefl _) ((below_column h.1 1 b).mpr he)
  omega

end Admissible
end Rows
end ClassicalFPP.SectionNine
