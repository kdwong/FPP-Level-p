import ClassicalFPP.SectionEightAreaEvaluation
import ClassicalFPP.SectionEightSplitHeights

/-! The off-diagonal blocks of an element commuting with each split axis. -/
noncomputable section
open Matrix
open scoped Matrix Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 2100
namespace ClassicalFPP.SectionEight.Areas
variable {n r δ : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem alternating_entry_self {X : M} (hx : ∀ i j, X i j = -X j i) (i : Fin n) :
    X i i = 0 := by linear_combination hx i i / 2

/-- If the upper alternating block vanishes on a given plane, the
commutation relation forces both blocks to vanish along that plane. -/
theorem plane_entries_zero (X Y : M) (hx : ∀ i j, X i j = -X j i)
    (a b : Fin n) (hab : a ≠ b) (h : (basic a b).val * Y = -(X * (basic a b).val))
    (hz : X a b = 0) (k : Fin n) :
    X k a = 0 ∧ X k b = 0 ∧ Y a k = 0 ∧ Y b k = 0 := by
  have h₀ : X b a = 0 := by rw [hx,hz,neg_zero]
  have h₁ := alternating_entry_self hx a
  have h₂ := alternating_entry_self hx b
  change (Matrix.single a b (1:ℂ) - Matrix.single b a 1) * Y =
    -(X * (Matrix.single a b 1 - Matrix.single b a 1)) at h
  rw [Matrix.sub_mul,Matrix.mul_sub] at h
  have he (i j : Fin n) := congrFun (congrFun h i) j
  have hy (i : Fin n) : Y a i = 0 ∧ Y b i = 0 := by
    have ha := he a i
    have hb := he b i
    by_cases hia : i = a
    · subst i
      simp [hab,hab.symm,hz,h₀,h₁,h₂] at ha hb
      exact ⟨hb,ha⟩
    by_cases hib : i = b
    · subst i
      simp [hab,hab.symm,hz,h₀,h₁,h₂] at ha hb
      exact ⟨hb,ha⟩
    simp [hab,hab.symm,hia,hib] at ha hb
    exact ⟨hb,ha⟩
  refine ⟨?_,?_,hy k⟩
  · have ht := he k b
    by_cases ha : k = a
    · subst k; exact h₁
    by_cases hb : k = b
    · subst k; exact h₀
    simpa [ha,hb,hab,hab.symm,eq_comm] using ht
  have ht := he k a
  by_cases ha : k = a
  · subst k; exact hz
  by_cases hb : k = b
  · subst k; exact h₂
  simpa [ha,hb,hab,hab.symm,eq_comm] using ht

end ClassicalFPP.SectionEight.Areas
