import ClassicalFPP.SectionFiveMinusculeRoots

/-! The first-zero and last-one boundaries of the quaternionic detecting rows. -/

noncomputable section
set_option autoImplicit false
namespace ClassicalFPP.SectionFive

/-- Raising the first zero of a dominant natural row preserves dominance
and nonnegativity. -/
theorem quaternionic_raise_first_zero_admissible {n : ℕ} (a : Weight n) (ha : Antitone a)
    (i : Fin n) (hz : a i = 0) (hfirst : ∀ j, j < i → a j ≠ 0) :
    Antitone (minusculeShift a (.inl i)) ∧ ∀ j, 0 ≤ minusculeShift a (.inl i) j := by
  constructor
  · intro j k hjk
    have h := ha hjk
    by_cases hji : j = i
    · subst j
      have hk0 : a k = 0 := by omega
      simp only [minusculeShift, Sum.elim_inl, hz, hk0, Nat.cast_zero]
      split_ifs <;> omega
    · by_cases hki : k = i
      · subst k
        have hjpos := hfirst j (lt_of_le_of_ne hjk hji)
        simp only [minusculeShift, Sum.elim_inl, if_neg hji, if_pos rfl, hz, Nat.cast_zero]
        omega
      · simp only [minusculeShift, Sum.elim_inl, if_neg hji, if_neg hki, add_zero]
        exact_mod_cast h
  · intro j
    simp only [minusculeShift, Sum.elim_inl]
    split_ifs <;> omega

/-- Lowering the last coordinate equal to one preserves dominance and
nonnegativity. -/
theorem quaternionic_lower_last_one_admissible {n : ℕ} (a : Weight n) (ha : Antitone a)
    (i : Fin n) (hone : a i = 1) (hlast : ∀ j, i < j → a j ≠ 1) :
    Antitone (minusculeShift a (.inr i)) ∧ ∀ j, 0 ≤ minusculeShift a (.inr i) j := by
  constructor
  · intro j k hjk
    have h := ha hjk
    by_cases hji : j = i
    · subst j
      by_cases hki : k = i
      · subst k; rfl
      · have hkne := hlast k (lt_of_le_of_ne hjk (Ne.symm hki))
        have hk0 : a k = 0 := by omega
        simp [minusculeShift, hki, hone, hk0]
    · by_cases hki : k = i
      · subst k
        simp only [minusculeShift, Sum.elim_inr, if_neg hji, if_pos rfl]
        omega
      · simp only [minusculeShift, Sum.elim_inr, if_neg hji, if_neg hki, add_zero]
        exact_mod_cast h
  · intro j
    by_cases hji : j = i
    · subst j; simp [minusculeShift, hone]
    · simp only [minusculeShift, Sum.elim_inr, if_neg hji, add_zero]
      exact Nat.cast_nonneg _

theorem quaternionic_exists_first_zero {n : ℕ} (a : Weight n) (hz : ∃ i, a i = 0) :
    ∃ i, a i = 0 ∧ ∀ j, j < i → a j ≠ 0 := by
  classical
  let J := Finset.univ.filter (fun i ↦ a i = 0)
  have hJ : J.Nonempty := by
    obtain ⟨i, hi⟩ := hz
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨J.min' hJ, (Finset.mem_filter.mp (J.min'_mem hJ)).2, ?_⟩
  intro j hj hj0
  exact (not_lt_of_ge (J.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩))) hj

theorem quaternionic_exists_last_one {n : ℕ} (a : Weight n) (hone : ∃ i, a i = 1) :
    ∃ i, a i = 1 ∧ ∀ j, i < j → a j ≠ 1 := by
  classical
  let J := Finset.univ.filter (fun i ↦ a i = 1)
  have hJ : J.Nonempty := by
    obtain ⟨i, hi⟩ := hone
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨J.max' hJ, (Finset.mem_filter.mp (J.max'_mem hJ)).2, ?_⟩
  intro j hj hj1
  exact (not_lt_of_ge (Finset.le_max' J j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩))) hj

end ClassicalFPP.SectionFive
