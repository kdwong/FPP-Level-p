import ClassicalFPP.SplitCompactCentralizer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionFour
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

/-- Reflecting a grade adjacent to zero preserves the graded Levi. Its
common coarsening with the original flag merges that grade, its negative,
and zero. The intersecting radicals have support on the three resulting
strict comparisons. -/
theorem exists_algebraic_endGradeReflection {n : ℕ} (c : Fin n → ℝ) {a : ℝ}
    (ha : 0 < a)
    (hgap : ∀ i : Fin n ⊕ Fin n, -a ≤ w c i → w c i ≤ a →
      w c i = -a ∨ w c i = 0 ∨ w c i = a) :
    ∃ y d : Fin n → ℝ,
      (∀ i : Fin n ⊕ Fin n, -a ≤ w c i → w c i ≤ a → w d i = 0) ∧
      (∀ i j : Fin n ⊕ Fin n, w d i < w d j → w c i < w c j ∧ w y i < w y j) ∧
      (∀ i j : Fin n ⊕ Fin n, w y i = w y j ↔ w c i = w c j) ∧
      (∀ i j : Fin n ⊕ Fin n, (w c i < w c j ∧ w y j < w y i) ↔
        (w c i = -a ∧ w c j = 0) ∨ (w c i = 0 ∧ w c j = a) ∨ (w c i = -a ∧ w c j = a)) ∧
      ∀ i j : Fin n ⊕ Fin n, (w c i < w c j ∧ w d i = w d j) ↔
        (w c i = -a ∧ w c j = 0) ∨ (w c i = 0 ∧ w c j = a) ∨ (w c i = -a ∧ w c j = a) := by
  let D (t : ℝ) := if -a ≤ t ∧ t ≤ a then 0 else t
  let E (t : ℝ) := if t = a ∨ t = -a then -t else t
  have hDodd (t : ℝ) : D (-t) = -D t := by
    unfold D
    split_ifs <;> grind
  have hDmono : Monotone D := by
    intro s t h
    unfold D
    split_ifs <;> grind
  have hEodd (t : ℝ) : E (-t) = -E t := by
    unfold E
    split_ifs <;> grind
  have hEa : E a = -a := if_pos (Or.inl rfl)
  have hEneg : E (-a) = a := by rw [hEodd, hEa, neg_neg]
  have hE0 : E 0 = 0 := if_neg (by rintro (h | h) <;> linarith)
  have hEinv : Function.Involutive E := by
    intro u
    by_cases h : u = a ∨ u = -a
    · rcases h with rfl | rfl
      · rw [hEa, hEneg]
      · rw [hEneg, hEa]
    · rw [show E u = u from if_neg h, show E u = u from if_neg h]
  have hneg : -a ≤ a := by linarith
  have hDa : D a = 0 := if_pos ⟨hneg, le_rfl⟩
  have hDneg : D (-a) = 0 := if_pos ⟨le_rfl, hneg⟩
  have hD0 : D 0 = 0 := if_pos ⟨neg_nonpos.mpr ha.le, ha.le⟩
  have hDE (t : ℝ) : D (E t) = D t := by
    rcases eq_or_ne t a with h | ha'
    · rw [h, hEa, hDneg, hDa]
    rcases eq_or_ne t (-a) with h | hn'
    · rw [h, hEneg, hDa, hDneg]
    rw [show E t = t from if_neg (not_or.mpr ⟨ha', hn'⟩)]
  let y := E ∘ c
  let d := D ∘ c
  have hy (i : Fin n ⊕ Fin n) : w y i = E (w c i) := by
    cases i with
    | inl i => rfl
    | inr i => exact (hEodd (c i)).symm
  have hd (i : Fin n ⊕ Fin n) : w d i = D (w c i) := by
    cases i with
    | inl i => rfl
    | inr i => exact (hDodd (c i)).symm
  have hdy (i : Fin n ⊕ Fin n) : w d i = D (w y i) := (hd i).trans (by rw [hy, hDE])
  refine ⟨y, d, ?_, ?_, fun i j ↦ by rw [hy, hy, hEinv.injective.eq_iff], ?_, ?_⟩
  · intro i h₁ h₂
    exact (hd i).trans (if_pos ⟨h₁, h₂⟩)
  · intro i j h
    exact ⟨lt_of_not_ge (fun h' ↦ (not_lt_of_ge (hDmono h')) (by simpa only [hd] using h)),
      lt_of_not_ge (fun h' ↦ (not_lt_of_ge (hDmono h')) (by simpa only [hdy] using h))⟩
  · intro i j
    constructor
    · rintro ⟨h, h'⟩
      have he : D (w c i) = D (w c j) := by
        apply le_antisymm (hDmono h.le)
        rw [← hd, ← hd, hdy, hdy]
        exact hDmono h'.le
      have hwindow : (-a ≤ w c i ∧ w c i ≤ a) ∧ (-a ≤ w c j ∧ w c j ≤ a) := by
        unfold D at he
        split_ifs at he <;> grind
      rcases hgap i hwindow.1.1 hwindow.1.2 with hi | hi | hi <;>
        rcases hgap j hwindow.2.1 hwindow.2.2 with hj | hj | hj <;>
        first
        | exact Or.inl ⟨hi, hj⟩
        | exact Or.inr (Or.inl ⟨hi, hj⟩)
        | exact Or.inr (Or.inr ⟨hi, hj⟩)
        | exfalso; linarith
    · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩) <;>
        rw [hy, hy, hi, hj] <;> simp only [hEa, hEneg, hE0] <;> constructor <;> linarith

  · intro i j
    constructor
    · rintro ⟨h, h'⟩
      rw [hd, hd] at h'
      have hwindow : (-a ≤ w c i ∧ w c i ≤ a) ∧ (-a ≤ w c j ∧ w c j ≤ a) := by
        unfold D at h'
        split_ifs at h' <;> grind
      rcases hgap i hwindow.1.1 hwindow.1.2 with hi | hi | hi <;>
        rcases hgap j hwindow.2.1 hwindow.2.2 with hj | hj | hj <;>
        first
        | exact Or.inl ⟨hi, hj⟩
        | exact Or.inr (Or.inl ⟨hi, hj⟩)
        | exact Or.inr (Or.inr ⟨hi, hj⟩)
        | exfalso; linarith
    · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩) <;>
        rw [hd, hd, hi, hj] <;> simp [hDa, hDneg, hD0, ha, (show -a < a by linarith)]

end ClassicalFPP.SectionFour