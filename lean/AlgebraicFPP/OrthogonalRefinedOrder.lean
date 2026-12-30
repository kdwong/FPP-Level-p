import AlgebraicFPP.OrthogonalGradeCentres
import AlgebraicFPP.OrthogonalIntervalRefinement
import AlgebraicFPP.OrientedPlaneSupport
import ClassicalFPP.UnitaryBlockInduction

/-! The restricted refined grading has the block order of the unitary
lowest compact type on the selected planes. -/

noncomputable section
open Module Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSix
open CompactFactor ClassicalFPP.SectionFour

variable {a b ε δ : ℕ} (s : PlaneSigns a b ε δ)
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin a ⊕ Fin b
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  {R : GradedRows α β ε δ t z p q}
  {H : Type} [AddCommGroup H] [Module ℂ H] (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ H)) (T : H)
local notation "d₀" => (dC) (fun k ↦ e k T)

variable [FiniteDimensional ℂ H]
local notation "C₀" => compactPlaneContent α β ε δ t
variable {d : UnitaryBlockDatum p q} {r : ℝ}
  (U : PositiveInterval α β ε δ t R.top R.bottom)
  (hα : Antitone α) (hβ : Antitone β) (hz : 0 < z)
  (hd : d.IsValid) (h : R.Matches d r)
  (hg : ∀ i, (s.basis e i T).re = intervalRefinement U.lower U.upper (compactPlaneContent α β ε δ t i))

include hα hβ hz hd h hg in
theorem refined_axis_content (i : Fin (p + q)) :
    ((d₀) (s.unitaryAxis R i)).re =
      (d.block (d.coordinateBlock i)).content - R.shift r := by
  let j := finSumFinEquiv.symm i
  have hgrade : intervalGrade U.lower U.upper ((C₀) (R.inclusion j)) = 1 := by
    have hf (k : Ix) : intervalGrade U.lower U.upper ((C₀) k) = Sum.elim U.x U.y k := by
      cases k <;> rfl
    rw [hf]
    exact (U.included_grade (R := R) hα hβ _).mpr ⟨j,rfl⟩
  rw [s.unitaryAxis_eval R e T, hg, intervalRefinement_formula U.positive U.le,
    if_pos (show |intervalGrade U.lower U.upper ((C₀) (R.inclusion j))| = 1 by
      rw [hgrade,abs_one])]
  exact h.centres hα hβ hz hd j

include hα hβ hz hd h hg in
theorem refined_axis_order (i k : Fin (p + q)) :
    ((d₀) (s.unitaryAxis R i)).re < ((d₀) (s.unitaryAxis R k)).re ↔
      d.coordinateBlock i < d.coordinateBlock k := by
  rw [refined_axis_content s e T (R := R) U hα hβ hz hd h hg,
    refined_axis_content s e T (R := R) U hα hβ hz hd h hg,sub_lt_sub_iff_right]
  exact hd.2.1.lt_iff_lt

end ClassicalFPP.SectionSix
