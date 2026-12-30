import AlgebraicFPP.Symplectic.PieriRows

/-! Induction on the sum of absolute values of a dominant integral row. -/

noncomputable section
set_option autoImplicit false

namespace ClassicalFPP.UnitaryPieri

variable {n : ℕ}

/-- A dominant row is obtained from zero by adding boxes to its positive
part and removing boxes from its negative part through dominant rows. -/
theorem dominant_induction (P : (Fin n → ℤ) → Prop) (hz : P 0)
    (hup : ∀ a i, Antitone a → Antitone (up a i) → P a → P (up a i))
    (hdown : ∀ a i, Antitone a → Antitone (down a i) → P a → P (down a i))
    (a : Fin n → ℤ) (ha : Antitone a) : P a := by
  classical
  induction a using (measure (fun a : Fin n → ℤ ↦ ∑ i, (a i).natAbs)).wf.induction with
  | h a ih =>
    by_cases hp : ∃ i, 0 < a i
    · let s := Finset.univ.filter (fun i ↦ 0 < a i)
      have hs : s.Nonempty := by simpa [Finset.Nonempty,s] using hp
      let i := s.max' hs
      have hi : 0 < a i := (Finset.mem_filter.mp (s.max'_mem hs)).2
      have hd : Antitone (down a i) := by
        apply down_dominant ha
        intro j hij
        have hj : a j ≤ 0 := le_of_not_gt fun h ↦
          hij.not_ge (Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
        exact Int.cast_lt.mpr (hj.trans_lt hi)
      have he : up (down a i) i = a := by ext j; simp [up,down]
      rw [← he]
      apply hup _ _ hd (he.symm ▸ ha)
      apply ih _ _ hd
      change (∑ j, (down a i j).natAbs) < ∑ j, (a j).natAbs
      apply Finset.sum_lt_sum
      · intro j _
        by_cases hj : j = i
        · subst j
          simp [down]
          omega
        simp [down,hj]
      exact ⟨i,Finset.mem_univ _,by simp [down]; omega⟩
    by_cases hn : ∃ i, a i < 0
    · let s := Finset.univ.filter (fun i ↦ a i < 0)
      have hs : s.Nonempty := by simpa [Finset.Nonempty,s] using hn
      let i := s.min' hs
      have hi : a i < 0 := (Finset.mem_filter.mp (s.min'_mem hs)).2
      have hu : Antitone (up a i) := by
        apply up_dominant ha
        intro j hji
        have hj : 0 ≤ a j := le_of_not_gt fun h ↦
          hji.not_ge (Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
        exact Int.cast_lt.mpr (hi.trans_le hj)
      have he : down (up a i) i = a := by ext j; simp [up,down]
      rw [← he]
      apply hdown _ _ hu (he.symm ▸ ha)
      apply ih _ _ hu
      change (∑ j, (up a i j).natAbs) < ∑ j, (a j).natAbs
      apply Finset.sum_lt_sum
      · intro j _
        by_cases hj : j = i
        · subst j
          simp [up]
          omega
        simp [up,hj]
      exact ⟨i,Finset.mem_univ _,by simp [up]; omega⟩
    have he : a = 0 := funext fun i ↦ le_antisymm
      (le_of_not_gt fun hi ↦ hp ⟨i,hi⟩) (le_of_not_gt fun hi ↦ hn ⟨i,hi⟩)
    exact he.symm ▸ hz

end ClassicalFPP.UnitaryPieri
