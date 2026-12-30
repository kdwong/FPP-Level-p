import AlgebraicFPP.OrientedShift
import ClassicalFPP.SectionSixOriginalPositiveIntervalShift

/-! Invariance of the noncompact determinant under reversal
of the orientation of a compact plane. Both the grading and the
tangent used to evaluate the determinant must be reoriented. -/

noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 470000
set_option maxRecDepth 2800

namespace ClassicalFPP.SectionSix

variable {a b ε δ : ℕ}

theorem RowSigns.oriented_plane (s : RowSigns a ε) (x : Fin a → ℝ)
    (i : CompactRowIndex (Fin ε) (Fin a)) :
    compactRowWeight (Fin ε) (Fin a) (flipBy s.flip x) (s.axis i) =
      compactRowWeight (Fin ε) (Fin a) x i := by
  rcases i with z | i | i
  · rfl
  · cases h : s.flip i <;> simp [axis,compactRowWeight,flipBy,h]
  cases h : s.flip i <;> simp [axis,compactRowWeight,flipBy,h]

namespace PlaneSigns

variable (s : PlaneSigns a b ε δ)

local notation "L" => compactRowWeight (Fin ε) (Fin a)
local notation "R" => compactRowWeight (Fin δ) (Fin b)
local notation "left" => flipBy s.top.flip
local notation "right" => flipBy s.bottom.flip

include s in
theorem trace_rectangle (x x' : Fin a → ℝ) (y y' : Fin b → ℝ) :
    (∑ p : NoncompactPositiveRectangle (L (left x)) (R (right y)),
      ((L (left x') p.val.1 : ℂ) - (R (right y') p.val.2 : ℂ))) =
      ∑ p : NoncompactPositiveRectangle (L x) (R y),
        ((L x' p.val.1 : ℂ) - (R y' p.val.2 : ℂ)) := by
  rw [rectangle_weight_sum_eq_ite (L (left x)) (R (right y))
      (fun i ↦ (L (left x') i : ℂ)) (fun j ↦ (R (right y') j : ℂ)),
    rectangle_weight_sum_eq_ite (L x) (R y) (fun i ↦ (L x' i : ℂ)) (fun j ↦ (R y' j : ℂ))]
  symm
  apply Fintype.sum_equiv (s.top.involutive.toPerm)
  intro i
  apply Fintype.sum_equiv (s.bottom.involutive.toPerm)
  intro j
  change (if R y j < L x i then ((L x' i : ℂ) - (R y' j : ℂ)) else 0) =
    if R (right y) (s.bottom.axis j) < L (left x) (s.top.axis i) then
      (L (left x') (s.top.axis i) : ℂ) - (R (right y') (s.bottom.axis j) : ℂ) else 0
  rw [s.bottom.oriented_plane,s.top.oriented_plane,s.bottom.oriented_plane,s.top.oriented_plane]

end PlaneSigns
end ClassicalFPP.SectionSix
