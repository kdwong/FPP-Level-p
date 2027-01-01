import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagMissingShort

/-! The terminal axis in the split case of Proposition 6.4. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 310000

namespace ClassicalFPP.SectionSeven.SignedOrder
variable {r : ℕ} (a : Grade r) (k : Fin r)
local notation "Ix" => Fin r ⊕ Fin r
local notation "ax" => (Sum.elim id id : Ix → Fin r)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

private def exchangeEnds (p : Ix) : Ix := if ax p = k then p.swap else p

private theorem exchange_twice : Function.Involutive (exchangeEnds k) := by
  intro p
  rcases p with i|i <;> by_cases h : i = k <;> simp [exchangeEnds,h]

private theorem reflected_weights (p : Ix) :
    w (fun i ↦ if i = k then -a.val i else a.val i) p = w a.val (exchangeEnds k p) := by
  rcases p with i|i <;> by_cases h : i = k <;>
    simp [exchangeEnds,OrdinaryInduction.splitDiagonalWeights,h]

/-- Change the sign of a single value in the grading. -/
def turnLast : Grade r :=
  ⟨fun i ↦ if i = k then -a.val i else a.val i,by
    intro p q e
    rw [reflected_weights,reflected_weights] at e
    exact (exchange_twice k).injective (a.property e)⟩

theorem turnLast_crosses (hy : ∀ i, 0 < a.val i)
    (hm : ∀ i, a.val k ≤ a.val i) {p q : Ix}
    (h : Crosses a (turnLast a k) p q) : ax p = k ∧ ax q = k := by
  have ha (i : Ix) : |w a.val i| = a.val (ax i) := by
    rcases i with i|i <;> simp [OrdinaryInduction.splitDiagonalWeights,abs_of_pos (hy i)]
  have ht (i : Ix) :
      w (turnLast a k).val i = if ax i = k then -w a.val i else w a.val i := by
    rcases i with i|i <;> by_cases h : i = k <;>
      simp [turnLast,OrdinaryInduction.splitDiagonalWeights,h]
  obtain ⟨h₁,h₂⟩ := h
  rw [ht,ht] at h₂
  by_cases ep : ax p = k
  · refine ⟨ep,?_⟩
    by_contra eq
    rw [if_neg eq,if_pos ep] at h₂
    have hlt : |w a.val q| < -w a.val p := abs_lt.mpr ⟨by simpa using h₁,h₂⟩
    have hle := hlt.trans_le (neg_le_abs _)
    rw [ha,ha,ep] at hle
    exact (hm _).not_gt hle
  by_cases eq : ax q = k
  · rw [if_pos eq,if_neg ep] at h₂
    have hlt : |w a.val p| < w a.val q := abs_lt.mpr ⟨h₂,h₁⟩
    have hle := hlt.trans_le (le_abs_self _)
    rw [ha,ha,eq] at hle
    exact ((hm _).not_gt hle).elim
  rw [if_neg eq,if_neg ep] at h₂
  exact (lt_asymm h₁ h₂).elim

theorem turnLast_adjacent (hy : ∀ i, 0 < a.val i)
    (hm : ∀ i, a.val k ≤ a.val i) :
    Adjacent a (turnLast a k) ∧ Crosses a (turnLast a k) (.inr k) (.inl k) := by
  constructor
  · intro p q u v hp hu t
    obtain ⟨p₁,q₁⟩ := turnLast_crosses a k hy hm hp
    obtain ⟨u₁,v₁⟩ := turnLast_crosses a k hy hm hu
    rw [p₁,q₁,u₁,v₁]
  · simp [Crosses,OrdinaryInduction.splitDiagonalWeights,turnLast,hy k]

#print axioms turnLast_adjacent
end ClassicalFPP.SectionSeven.SignedOrder
