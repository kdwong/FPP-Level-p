import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagCartanMatrices
import AlgebraicFPP.OrthogonalRowSigns
import ClassicalFPP.SectionSixRealAxes

/-! In even dimension interchanging the two real axes of the last plane negates its weight. -/
noncomputable section
open Matrix Complex Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 610000
namespace ClassicalFPP.SectionSix.RowSigns
variable {n δ : ℕ} (s : RowSigns n δ)

def placement : VectorIndex n δ ≃ CompactRowIndex (Fin δ) (Fin n) :=
  (Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumComm _ _).trans s.involutive.toPerm)

theorem placement_left (i : Fin n) : s.placement (.inl i) =
    if s.flip i then .inr (.inr i) else .inr (.inl i) := rfl

theorem placement_right (i : Fin n) : s.placement (.inr (.inl i)) =
    if s.flip i then .inr (.inl i) else .inr (.inr i) := rfl

theorem placement_last (z : Fin δ) : s.placement (.inr (.inr z)) = .inl z := rfl

theorem entry_left (x : Fin n → ℂ) (i : Fin n) (j : VectorIndex n δ) :
    realRowMatrix (Fin δ) x (s.placement j) (s.placement (.inl i)) =
    if j = .inr (.inl i) then I * (s.unit i • x i) else 0 := by
  rcases j with j|j|z
  · by_cases h : j = i
    · subst j; cases hi : s.flip i <;> simp [placement_left,hi,realRowMatrix,fromBlocks]
    cases hi : s.flip i <;> cases hj : s.flip j <;>
      simp [placement_left,hi,hj,realRowMatrix,fromBlocks,diagonal_apply,h]
  · by_cases h : j = i
    · subst j; cases hi : s.flip i <;>
        simp [placement_left,placement_right,hi,realRowMatrix,fromBlocks,unit,Units.smul_def]
    cases hi : s.flip i <;> cases hj : s.flip j <;>
      simp [placement_left,placement_right,hi,hj,realRowMatrix,fromBlocks,diagonal_apply,h]
  cases hi : s.flip i <;> simp [placement_left,placement_last,hi,realRowMatrix,fromBlocks]

theorem entry_right (x : Fin n → ℂ) (i : Fin n) (j : VectorIndex n δ) :
    realRowMatrix (Fin δ) x (s.placement j) (s.placement (.inr (.inl i))) =
    if j = .inl i then -I * (s.unit i • x i) else 0 := by
  rcases j with j|j|z
  · by_cases h : j = i
    · subst j; cases hi : s.flip i <;>
        simp [placement_left,placement_right,hi,realRowMatrix,fromBlocks,unit,Units.smul_def]
    cases hi : s.flip i <;> cases hj : s.flip j <;>
      simp [placement_left,placement_right,hi,hj,realRowMatrix,fromBlocks,diagonal_apply,h]
  · by_cases h : j = i
    · subst j; cases hi : s.flip i <;> simp [placement_right,hi,realRowMatrix,fromBlocks]
    cases hi : s.flip i <;> cases hj : s.flip j <;>
      simp [placement_right,hi,hj,realRowMatrix,fromBlocks,diagonal_apply,h]
  cases hi : s.flip i <;> simp [placement_right,placement_last,hi,realRowMatrix,fromBlocks]

theorem entry_last (x : Fin n → ℂ) (z : Fin δ) (j : VectorIndex n δ) :
    realRowMatrix (Fin δ) x (s.placement j) (s.placement (.inr (.inr z))) = 0 := by
  rw [placement_last]
  cases s.placement j <;> rfl

#print axioms entry_right
end ClassicalFPP.SectionSix.RowSigns
