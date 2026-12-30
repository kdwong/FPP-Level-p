import AlgebraicFPP.OrthogonalIntervalWeight
import AlgebraicFPP.OrthogonalGradeSpectrum

/-! Numbers of full Cartan coordinates below and at the chosen
unitary component of an orthogonal Levi. -/


noncomputable section
open scoped Classical TensorProduct
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSix

variable {a b ε δ p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
local notation "C₀" => compactPlaneContent α β ε δ t
local notation "G₀" => planeGrade α β ε δ t
local notation "S₀" => planeSite α β ε δ

namespace PositiveInterval

variable {R : GradedRows α β ε δ t z p q} (U : PositiveInterval α β ε δ t R.top R.bottom)

/-- The interval grading on the full Cartan vanishes on the
noncompact coordinate coming from two odd axes. -/
def fullGrade : FullIndex a b ε δ → ℝ :=
  Sum.elim (Sum.elim U.x U.y) (fun _ ↦ 0)

theorem fullGrade_one (hα : Antitone α) (hβ : Antitone β) (j : Fin p ⊕ Fin q) :
    U.fullGrade (R.fullIndex j) = 1 := by
  cases j with
  | inl i => exact (U.first hα hβ).grade_one i
  | inr i => exact (U.second hα hβ).grade_one i

private theorem filter_sum {I J : Type} [Fintype I] [Fintype J]
    (f : I ⊕ J → Prop) [DecidablePred f] :
    (Finset.univ.filter f).card =
      (Finset.univ.filter (fun i ↦ f (.inl i))).card +
      (Finset.univ.filter (fun j ↦ f (.inr j))).card := by
  simpa only [Finset.sum_boole,Nat.cast_id] using
    Fintype.sum_sum_type (fun i ↦ if f i then (1 : ℕ) else 0)

theorem fullGrade_below :
    (Finset.univ.filter (fun i ↦ |U.fullGrade i| < 1)).card =
      planesBelow U.x + planesBelow U.y + ε * δ := by
  rw [filter_sum,filter_sum (I := Fin a) (J := Fin b)]
  simp [fullGrade,fun i ↦ abs_of_nonneg (U.x_nonneg i),fun i ↦ abs_of_nonneg (U.y_nonneg i),
    planesBelow,Fintype.card_prod]

theorem fullGrade_card (hα : Antitone α) (hβ : Antitone β) :
    (Finset.univ.filter (fun i ↦ |U.fullGrade i| = 1)).card = p + q := by
  rw [filter_sum,filter_sum (I := Fin a) (J := Fin b)]
  simp [fullGrade,fun i ↦ abs_of_nonneg (U.x_nonneg i),fun i ↦ abs_of_nonneg (U.y_nonneg i),
    (U.first hα hβ).card,(U.second hα hβ).card]

end PositiveInterval
end ClassicalFPP.SectionSix
