import ClassicalFPP.SectionNineComplexRows

/-! The residual real move inserts a row of length two before the rows
of length one. The statement also covers the absence of rows of length one. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 440000
namespace ClassicalFPP.SectionNine
namespace Rows
variable {n N : ℕ} {μ τ ξ : Fin n → ℕ} {i j : Fin n}

/-- First row shorter than two and first empty row, with the partition
padded by zeros. The unused part of the first two columns has length at least two. -/
structure RealBlock (N : ℕ) (μ : Fin n → ℕ) (i j : Fin n) : Prop where
  order : Antitone μ
  before (k : Fin n) : k < i → 2 ≤ μ k
  short : μ i < 2
  nonzero (k : Fin n) : k < j → 0 < μ k
  empty : μ j = 0
  room : column μ 1 + column μ 2 + 2 ≤ N

def insertTwo (μ : Fin n → ℕ) (i j k : Fin n) :=
  μ k + (if k = i then 1 else 0) + (if k = j then 1 else 0)

theorem insert_le (μ : Fin n → ℕ) (i j k) : μ k ≤ insertTwo μ i j k := by
  unfold insertTwo
  omega

namespace RealBlock
variable (h : RealBlock N μ i j)
include h

theorem ordered : i ≤ j := le_of_not_gt fun hj ↦ by
  have := h.before j hj
  have := h.empty
  omega

theorem interlace : Horizontal (insertTwo μ i j) μ := by
  refine ⟨insert_le μ i j,?_⟩
  intro a b hab
  have ha : b = i → 2 ≤ μ a := by rintro rfl; exact h.before _ hab
  have hb : b = j → 0 < μ a := by rintro rfl; exact h.nonzero _ hab
  have := h.order hab.le
  have := h.short
  have := h.empty
  unfold insertTwo
  split_ifs <;> subst_vars <;> omega

theorem dominant : Antitone (insertTwo μ i j) := by
  intro a b hab
  rcases hab.eq_or_lt with rfl|hlt
  · exact le_rfl
  exact (h.interlace.2 a b hlt).trans (insert_le μ i j a)

theorem columns : column (insertTwo μ i j) 1 = column μ 1 + 1 ∧
    column (insertTwo μ i j) 2 = column μ 2 + 1 := by
  have he := h.empty
  have hl := h.short
  have hi : i ≠ j → 0 < μ i := fun hne ↦ h.nonzero i (lt_of_le_of_ne h.ordered hne)
  constructor
  · have hs : (Finset.univ.filter (fun k ↦ 1 ≤ insertTwo μ i j k)) =
        insert j (Finset.univ.filter (fun k ↦ 1 ≤ μ k)) := by
      ext k
      rw [Finset.mem_filter,Finset.mem_insert,Finset.mem_filter]; simp only [Finset.mem_univ,true_and,insertTwo]
      split_ifs <;> subst_vars <;> omega
    rw [column,column,hs,Finset.card_insert_of_notMem]
    simp [he]
  have hs : (Finset.univ.filter (fun k ↦ 2 ≤ insertTwo μ i j k)) =
      insert i (Finset.univ.filter (fun k ↦ 2 ≤ μ k)) := by
    ext k
    rw [Finset.mem_filter,Finset.mem_insert,Finset.mem_filter]; simp only [Finset.mem_univ,true_and,insertTwo]
    split_ifs <;> subst_vars <;> omega
  rw [column,column,hs,Finset.card_insert_of_notMem]
  simp [hl]

theorem orthogonal : TwoBoxes N μ (insertTwo μ i j) μ := by
  have h₀ := h.room
  obtain ⟨h₁,h₂⟩ := h.columns
  refine ⟨⟨h.order,by omega⟩,⟨h.dominant,by omega⟩,?_,h.order,
    ⟨fun k ↦ le_rfl,fun _ _ hlt ↦ h.order hlt.le⟩,h.interlace,?_,?_⟩
  · intro he
    rw [he] at h₁
    omega
  · have he (k) : insertTwo μ i j k - μ k =
        (if k = i then 1 else 0) + (if k = j then 1 else 0) := by unfold insertTwo; omega
    simp [size,he,Finset.sum_add_distrib]
  exact fun _ e _ ↦ (by omega : False).elim

end RealBlock
end Rows
end ClassicalFPP.SectionNine
