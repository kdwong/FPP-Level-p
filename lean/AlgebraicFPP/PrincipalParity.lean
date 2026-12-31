import SharedGK.Modules.Basic
import ClassicalFPP.SectionSevenLineRows
import AlgebraicFPP.SpinRealFrame
import AlgebraicFPP.SpinZeroDimensions

/-! The residual row dimensions when both ambient rows are odd. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option maxHeartbeats 640000

namespace ClassicalFPP.SectionSeven
open Axes


variable {a b c d ε δ : ℕ}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b))
      (c+d) c)

include f in
theorem frame_odd (hd : d ≤ 1) (he : ε = 1) (hδ : δ = 1) :
    d = 0 ∧ c % 2 = 1 := by
  rcases f with ⟨u,v⟩|⟨u,v⟩ <;>
    have hu := Fintype.card_congr u <;> have hv := Fintype.card_congr v <;>
    simp only [CompactRowIndex,Fintype.card_sum,Fintype.card_fin] at hu hv <;> omega

theorem frame_nonempty (hε : ε ≤ 1) (hδ : δ ≤ 1)
    (hn : 2 < Fintype.card (OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b))) :
    Nonempty (Fin a ⊕ Fin b) := by
  rw [← Fintype.card_pos_iff]
  simp only [OrthogonalCompactIndex,CompactRowIndex,Fintype.card_sum,Fintype.card_fin] at hn ⊢
  omega

#print axioms frame_odd
#print axioms frame_nonempty
end ClassicalFPP.SectionSeven
