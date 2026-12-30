import AlgebraicFPP.OrthogonalGradedRows
import AlgebraicFPP.PositiveInterval

/-! Extremal compact contents of a positive grade and the determinant shift. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionFour
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

variable {a b ε δ p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
local notation "C₀" => compactPlaneContent α β ε δ t
local notation "G₀" => planeGrade α β ε δ t
local notation "S₀" => planeSite α β ε δ

namespace GradedRows

variable (R : GradedRows α β ε δ t z p q)

/-- The least and greatest contents of a nonempty grade delimit both
ordered rows, including the case in which one row is empty. -/
theorem interval (hz : 0 < z) (hne : ∃ i, (G₀) i = z) :
    Nonempty (PositiveInterval α β ε δ t R.top R.bottom) := by
  let S := (Finset.univ.filter (fun i ↦ (G₀) i = z)).image (C₀)
  have hs (x : ℝ) : x ∈ S ↔ ∃ i, (G₀) i = z ∧ (C₀) i = x := by
    simp only [S,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  obtain ⟨u,hu⟩ := hne
  have hn : S.Nonempty := ⟨_,(hs _).mpr ⟨u,hu,rfl⟩⟩
  obtain ⟨i,hi,hmin⟩ := (hs _).mp (S.min'_mem hn)
  obtain ⟨j,hj,hmax⟩ := (hs _).mp (S.max'_mem hn)
  have he (k : Fin a ⊕ Fin b) :
      S.min' hn ≤ (C₀) k ∧ (C₀) k ≤ S.max' hn ↔ (G₀) k = z := by
    constructor
    · rintro ⟨h₁,h₂⟩
      have hle := contentChainGrading_monotone (C₀)
      exact le_antisymm ((hle (h₂.trans_eq hmax.symm)).trans_eq hj)
        (hi.symm.trans_le (hle (hmin.trans_le h₁)))
    intro hk
    have hm : (C₀) k ∈ S := (hs _).mpr ⟨k,hk,rfl⟩
    exact ⟨S.min'_le _ hm,S.le_max' _ hm⟩
  have hp := (contentChainGrading_pos_iff (C₀) i).mp (hz.trans_eq hi.symm)
  exact ⟨⟨S.min' hn,S.max' hn,hp.trans_eq hmin,S.min'_le _ (S.max'_mem hn),
    fun k ↦ (he (.inl k)).trans (R.top_range k).symm,
    fun k ↦ (he (.inr k)).trans (R.bottom_range k).symm⟩⟩

variable (U : PositiveInterval α β ε δ t R.top R.bottom)

theorem below_iff (hne : ∃ i, (G₀) i = z) (i : Fin a ⊕ Fin b) :
    (G₀) i < z ↔ (C₀) i < U.lower := by
  have hm (k : Fin a ⊕ Fin b) :
      U.lower ≤ (C₀) k ∧ (C₀) k ≤ U.upper ↔ (G₀) k = z := by
    cases k with
    | inl j => exact (U.top _).trans (R.top_range _)
    | inr j => exact (U.bottom _).trans (R.bottom_range _)
  obtain ⟨j,hj⟩ := hne
  obtain ⟨hl,hu⟩ := (hm j).mpr hj
  have hle := contentChainGrading_monotone (C₀)
  constructor
  · intro h
    have hlt : (C₀) i < (C₀) j := lt_of_not_ge fun h' ↦ h.not_ge (hj.symm.trans_le (hle h'))
    exact lt_of_not_ge fun h' ↦ h.ne ((hm i).mp ⟨h',hlt.le.trans hu⟩)
  intro h
  exact lt_of_le_of_ne ((hle (h.le.trans hl)).trans_eq hj)
    (fun h' ↦ h.not_ge ((hm i).mpr h').1)

theorem lower_count (hne : ∃ i, (G₀) i = z) :
    (Finset.univ.filter (fun i ↦ (G₀) i < z)).card =
      planesBelow U.x + planesBelow U.y := by
  have hg (i : Fin a ⊕ Fin b) :
      (G₀) i < z ↔ Sum.elim U.x U.y i < 1 := by
    rw [R.below_iff U hne]
    have h : Sum.elim U.x U.y i = intervalGrade U.lower U.upper ((C₀) i) := by
      cases i <;> rfl
    rw [h,intervalGrade_nonneg U.positive U.le (compactPlaneContent_nonneg α β ε δ t i)]
    by_cases hi : (C₀) i < U.lower
    · simp [hi,not_le.mpr hi,not_lt.mpr (hi.le.trans U.le)]
    rw [if_pos (le_of_not_gt hi)]
    split_ifs <;> norm_num [hi]
  have hs := multiset_map_univ_sum (Sum.elim U.x U.y)
  have hc := congrArg (fun m : Multiset ℝ ↦ (m.filter (· < 1)).card) hs
  simp only [Multiset.filter_add,Multiset.card_add,Multiset.filter_map,Multiset.card_map,
    Function.comp_def,Sum.elim_inl,Sum.elim_inr] at hc
  have hf : (Finset.univ.filter (fun i ↦ (G₀) i < z)) =
      (Finset.univ.filter (fun i ↦ Sum.elim U.x U.y i < 1)) := by
    ext i; simp only [Finset.mem_filter,hg]
  rw [hf]
  exact hc

/-- The sum of the determinant translation and the spectral displacement
is the negative half-trace of the radical on the retained coordinates. -/
theorem shift_add_character (hne : ∃ i, (G₀) i = z) (r : ℝ) :
    R.shift r + U.character r =
      -(((p : ℝ) + q - 1 + ε + δ) / 2 + (planesBelow U.x : ℝ) + planesBelow U.y) := by
  rw [shift,R.lower_count U hne,PositiveInterval.character,intervalTranslation,Nat.cast_add]
  ring

end GradedRows
end ClassicalFPP.SectionSix
