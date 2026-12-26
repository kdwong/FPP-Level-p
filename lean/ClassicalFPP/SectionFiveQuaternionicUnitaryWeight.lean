import ClassicalFPP.SectionFiveMinusculeRoots
import ClassicalFPP.UnitaryBlockData

/-! The two shifted unitary rows and the additional quaternionic compact wall. -/

noncomputable section
open ClassicalFPP.SectionFour

namespace ClassicalFPP.SectionFive

/-- The unitary compact weight with the same shifted sites as the two quaternionic rows. -/
def quaternionicUnitaryWeight {p q : ℕ} (α : Weight p) (β : Weight q) : UnitaryWeight p q :=
  ⟨fun i ↦ (α i : ℝ) + p + 1, fun j ↦ (β j : ℝ) + q + 1⟩

theorem quaternionicUnitaryWeight_dominant {p q : ℕ} (α : Weight p) (β : Weight q)
    (hα : Antitone α) (hβ : Antitone β) : (quaternionicUnitaryWeight α β).IsDominantIntegral := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp [quaternionicUnitaryWeight]
    have h : (α j : ℝ) ≤ (α i : ℝ) := by exact_mod_cast hα hij
    linarith
  · intro i j hij
    dsimp [quaternionicUnitaryWeight]
    have h : (β j : ℝ) ≤ (β i : ℝ) := by exact_mod_cast hβ hij
    linarith
  · intro i
    exact ⟨(α i : ℤ) + p + 1, by simp [quaternionicUnitaryWeight]⟩
  · intro j
    exact ⟨(β j : ℤ) + q + 1, by simp [quaternionicUnitaryWeight]⟩

/-- Dominance of a unitary directional shift gives dominance of the corresponding signed rows. -/
theorem quaternionicUnitaryWeight_shift_antitone {p q : ℕ}
    (α : Weight p) (β : Weight q) (direction : UnitaryDirection) (i : Fin p) (j : Fin q)
    (hshift : ((quaternionicUnitaryWeight α β).shift direction i j).IsDominantIntegral) :
    Antitone (minusculeShift α (if direction = .plus then .inl i else .inr i)) ∧
      Antitone (minusculeShift β (if direction = .plus then .inr j else .inl j)) := by
  have ht (k : Fin p) :
      (minusculeShift α (if direction = .plus then .inl i else .inr i) k : ℝ) + p + 1 =
        ((quaternionicUnitaryWeight α β).shift direction i j).top k := by
    cases direction <;> simp [quaternionicUnitaryWeight, UnitaryWeight.shift, minusculeShift]
    all_goals split_ifs <;> push_cast <;> ring
  have hb (k : Fin q) :
      (minusculeShift β (if direction = .plus then .inr j else .inl j) k : ℝ) + q + 1 =
        ((quaternionicUnitaryWeight α β).shift direction i j).bottom k := by
    cases direction <;> simp [quaternionicUnitaryWeight, UnitaryWeight.shift, minusculeShift]
    all_goals split_ifs <;> push_cast <;> ring
  constructor
  · intro a b hab
    have h := hshift.1 hab
    rw [← ht a, ← ht b] at h
    exact_mod_cast (add_le_add_iff_right _).mp ((add_le_add_iff_right _).mp h)
  · intro a b hab
    have h := hshift.2.1 hab
    rw [← hb a, ← hb b] at h
    exact_mod_cast (add_le_add_iff_right _).mp ((add_le_add_iff_right _).mp h)

private theorem minusculeShift_lower {r : ℕ} (γ : Weight r) (i : Fin r) :
    minusculeShift γ (.inr i) = fun k ↦ (γ k : ℤ) - if k = i then 1 else 0 := by
  funext k
  by_cases hk : k = i <;> simp [minusculeShift, hk, sub_eq_add_neg]

/-- Above content one, both signed rows are dominant and nonnegative. -/
theorem quaternionicUnitaryWeight_shift_admissible {p q : ℕ}
    (α : Weight (p + 1)) (β : Weight (q + 1)) (hα : Antitone α) (hβ : Antitone β)
    (direction : UnitaryDirection) (i : Fin (p + 1)) (j : Fin (q + 1))
    (hshift : ((quaternionicUnitaryWeight α β).shift direction i j).IsDominantIntegral)
    (hc : 1 < content (sites α β) (if direction = .plus then site β j else site α i)) :
    (Antitone (minusculeShift α (if direction = .plus then .inl i else .inr i)) ∧
      ∀ k, 0 ≤ minusculeShift α (if direction = .plus then .inl i else .inr i) k) ∧
    (Antitone (minusculeShift β (if direction = .plus then .inr j else .inl j)) ∧
      ∀ k, 0 ≤ minusculeShift β (if direction = .plus then .inr j else .inl j) k) := by
  have ha := quaternionicUnitaryWeight_shift_antitone α β direction i j hshift
  cases direction with
  | plus =>
    simp only [reduceCtorEq, ite_true, ite_false] at ha hc ⊢
    rw [minusculeShift_lower] at ha ⊢
    refine ⟨⟨ha.1, ?_⟩, ha.2, ?_⟩
    · intro k
      dsimp [minusculeShift]
      split_ifs <;> omega
    · exact second_lowering_nonnegative_above_one hα hβ j ha.2 hc
  | minus =>
    simp only [reduceCtorEq, ite_true, ite_false] at ha hc ⊢
    rw [minusculeShift_lower] at ha ⊢
    refine ⟨⟨ha.1, ?_⟩, ha.2, ?_⟩
    · exact lowering_nonnegative_above_one hα hβ i ha.1 hc
    · intro k
      dsimp [minusculeShift]
      split_ifs <;> omega

end ClassicalFPP.SectionFive
