import ClassicalFPP.SectionFiveProjection
import Mathlib.Data.Finset.Max

/-! The two row lengths of a quaternionic compact content. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ClassicalFPP.SectionFive

variable {p q : ℕ} {α : Weight p} {β : Weight q}

private def belowRow (β : Weight q) (B : ℕ) :=
  Finset.univ.filter (fun i ↦ site β i < B)

private theorem below_from_row (hα : Antitone α) (β : Weight q) (i : Fin p) :
    ((sites α β).filter (· < site α i)).card =
      (p - (i.val + 1)) + (belowRow β (site α i)).card := by
  rw [sites,Multiset.filter_add,Multiset.card_add,row_below_at_index hα,
    rowSites,Multiset.filter_map,Multiset.card_map]
  rfl

private theorem tie_le_one (hα : Antitone α) (hβ : Antitone β) (B : ℕ) :
    (sites α β).count B - 1 ≤ 1 := by
  have := row_count_le_one hα B
  have := row_count_le_one hβ B
  rw [sites,Multiset.count_add]
  omega

private theorem equal_content_count (S : Multiset ℕ) {B C : ℕ}
    (h : content S B = content S C) :
    2 * B + 2 * (S.filter (· < C)).card + (S.count C - 1) =
    2 * C + 2 * (S.filter (· < B)).card + (S.count B - 1) := by
  unfold content at h
  have e : 2 * (B : ℝ) + 2 * ((S.filter (· < C)).card : ℝ) + ((S.count C - 1 : ℕ) : ℝ) =
      2 * (C : ℝ) + 2 * ((S.filter (· < B)).card : ℝ) + ((S.count B - 1 : ℕ) : ℝ) := by
    linarith
  exact_mod_cast e

/-- Between two sites of the first row of equal content there are
at least as many sites of the second row as there are steps in the
first row. Include the smaller endpoint and omit the larger one. -/
theorem equal_content_interval (hα : Antitone α) (hβ : Antitone β) {i j : Fin p} (hij : i ≤ j)
    (h : content (sites α β) (site α i) = content (sites α β) (site α j)) :
    j.val - i.val + (belowRow β (site α j)).card ≤ (belowRow β (site α i)).card := by
  have eq := equal_content_count _ h
  rw [below_from_row hα,below_from_row hα] at eq
  have ht := tie_le_one hα hβ (site α i)
  have hle := hα hij
  have hi := i.isLt
  have hj := j.isLt
  change i.val ≤ j.val at hij
  generalize (sites α β).count (site α i) = n at eq ht
  generalize (sites α β).count (site α j) = m at eq
  generalize (belowRow β (site α i)).card = r at eq ⊢
  generalize (belowRow β (site α j)).card = s at eq ⊢
  unfold site at eq
  omega

private theorem row_mem (α : Weight p) (i : Fin p) : site α i ∈ rowSites α :=
  Multiset.mem_map.mpr ⟨i,Finset.mem_val.mpr (Finset.mem_univ _),rfl⟩

private def rowAt (S : Multiset ℕ) (α : Weight p) (x : ℝ) :=
  Finset.univ.filter fun i ↦ content S (site α i) = x

theorem content_row_le (hα : Antitone α) (hβ : Antitone β) (x : ℝ) :
    (rowAt (sites α β) α x).card ≤ (rowAt (sites α β) β x).card + 1 := by
  let S := sites α β
  let A := rowAt S α x
  let B := rowAt S β x
  change A.card ≤ B.card + 1
  by_cases h : A.Nonempty
  · let i := A.min' h
    let j := A.max' h
    have hi : i ∈ A := A.min'_mem h
    have hj : j ∈ A := A.max'_mem h
    have h₁ : content S (site α i) = x := (Finset.mem_filter.mp hi).2
    have h₂ : content S (site α j) = x := (Finset.mem_filter.mp hj).2
    have hij : i ≤ j := A.min'_le _ hj
    have hd := equal_content_interval hα hβ hij (h₁.trans h₂.symm)
    have hsize : A.card ≤ j.val + 1 - i.val := by
      rw [← Fin.card_Icc]
      exact Finset.card_le_card fun k hk ↦
        Finset.mem_Icc.mpr ⟨A.min'_le _ hk,A.le_max' _ hk⟩
    have sub : belowRow β (site α i) ⊆ belowRow β (site α j) ∪ B := by
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      by_cases hz : site β k < site α j
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
      have hs := content_monotone_on_sites hα hβ
      have hm : site β k ∈ S := Multiset.mem_add.mpr (.inr (row_mem β k))
      have hmi : site α i ∈ S := Multiset.mem_add.mpr (.inl (row_mem α i))
      have hmj : site α j ∈ S := Multiset.mem_add.mpr (.inl (row_mem α j))
      have hx : content S (site β k) = x :=
        le_antisymm ((hs hm hmi hk'.le).trans h₁.le)
          (h₂.symm.le.trans (hs hmj hm (le_of_not_gt hz)))
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
    have hc := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]
    exact Nat.zero_le _

/-- For any content the two row multiplicities differ by at most one. -/
theorem quaternionic_content_balance (hα : Antitone α) (hβ : Antitone β) (x : ℝ) :
    let A := Finset.univ.val.map (fun i ↦ content (sites α β) (site α i))
    let B := Finset.univ.val.map (fun j ↦ content (sites α β) (site β j))
    A.count x ≤ B.count x + 1 ∧ B.count x ≤ A.count x + 1 := by
  have hl := content_row_le hα hβ x
  have hr := content_row_le hβ hα x
  rw [show sites β α = sites α β from add_comm _ _] at hr
  dsimp only
  simp only [Multiset.count_map,eq_comm (a := x)]
  exact ⟨hl,hr⟩

end ClassicalFPP.SectionFive
