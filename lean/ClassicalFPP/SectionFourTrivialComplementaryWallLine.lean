import ClassicalFPP.SectionFourTrivialIntermediateParabolic

/-! The complementary sequence of split flags on a single affine line. -/

noncomputable section

open scoped BigOperators
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (x : Fin n → ℝ) (E : Finset (Fin n))

local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)
local notation "d" => trivialLineMovingGrading E

/-- An affine family of gradings from the opposite flag to the
intermediate flag. This variable indexes flags, independently of the
deformation parameter of the algebraic standard modules. -/
def complementaryWallLine (s : ℝ) : Fin n → ℝ := fun i ↦ s * d i - x i

private theorem complementaryWallLine_signed (s : ℝ) (i : Ax) :
    w (complementaryWallLine x E s) i = s * w d i - w x i := by
  cases i <;> simp [complementaryWallLine, OrdinaryInduction.splitDiagonalWeights] <;> ring

@[simp] theorem complementaryWallLine_zero : complementaryWallLine x E 0 = -x := by
  funext i
  simp [complementaryWallLine]

theorem complementaryWallLine_intermediate :
    complementaryWallLine x E (1 + 2 * ∑ i, |x i|) = trivialLineIntermediateSplit x E := rfl

/-- The unique crossing of the two grades with unequal slopes. -/
def complementaryWallTime (i j : Ax) : ℝ := (w x j - w x i) / (w d j - w d i)

/-- At equal slopes the fine eigenspaces stay unchanged. -/
theorem complementaryWallLine_sameSlope (s : ℝ) (i j : Ax) (h : w d i = w d j) :
    (w (complementaryWallLine x E s) i < w (complementaryWallLine x E s) j ↔ w x j < w x i) ∧
    (w (complementaryWallLine x E s) i = w (complementaryWallLine x E s) j ↔ w x i = w x j) := by
  rw [complementaryWallLine_signed, complementaryWallLine_signed, h]
  constructor <;> constructor <;> intro h <;> linarith

/-- For an ordered pair of distinct slopes, lowering the flag variable
crosses the corresponding wall in a fixed direction, exactly once. -/
theorem complementaryWallLine_comparison (s : ℝ) (i j : Ax) (h : w d i < w d j) :
    (w (complementaryWallLine x E s) i < w (complementaryWallLine x E s) j ↔
      complementaryWallTime x E i j < s) ∧
    (w (complementaryWallLine x E s) i = w (complementaryWallLine x E s) j ↔
      s = complementaryWallTime x E i j) ∧
    (w (complementaryWallLine x E s) j < w (complementaryWallLine x E s) i ↔
      s < complementaryWallTime x E i j) := by
  have hd : 0 < w d j - w d i := sub_pos.mpr h
  rw [complementaryWallLine_signed, complementaryWallLine_signed]
  refine ⟨?_, ?_, ?_⟩
  · unfold complementaryWallTime
    rw [div_lt_iff₀ hd]
    constructor <;> intro h <;> linarith [mul_sub s (w d j) (w d i)]
  · unfold complementaryWallTime
    rw [eq_div_iff (ne_of_gt hd)]
    constructor <;> intro h <;> linarith [mul_sub s (w d j) (w d i)]
  · unfold complementaryWallTime
    rw [lt_div_iff₀ hd]
    constructor <;> intro h <;> linarith [mul_sub s (w d j) (w d i)]

/-- Every complementary wall time lies strictly between the two
specified flags when the original flag refines the moving grading. -/
theorem complementaryWallTime_inside
    (href : ∀ i j : Ax, w d i < w d j → w x i < w x j)
    (i j : Ax) (h : w d i < w d j) :
    0 < complementaryWallTime x E i j ∧ complementaryWallTime x E i j < 1 + 2 * ∑ j, |x j| := by
  refine ⟨div_pos (sub_pos.mpr (href i j h)) (sub_pos.mpr h), ?_⟩
  apply ((complementaryWallLine_comparison x E _ i j h).1).mp
  rw [complementaryWallLine_intermediate, trivialLineIntermediate_signed_lt]
  exact Or.inl h

/-- Interchanging the endpoints does not change their crossing time. -/
theorem complementaryWallTime_swap (i j : Ax) :
    complementaryWallTime x E i j = complementaryWallTime x E j i := by
  unfold complementaryWallTime
  rw [← neg_sub (w x i) (w x j), ← neg_sub (w d i) (w d j), neg_div_neg_eq]
/-- The common eigenspaces of the original flag persist throughout the
complementary segment. Any extra equality is precisely a wall time. -/
theorem complementaryWallLine_eq_iff (s : ℝ) (i j : Ax) :
    w (complementaryWallLine x E s) i = w (complementaryWallLine x E s) j ↔
      (w d i = w d j ∧ w x i = w x j) ∨
        (w d i ≠ w d j ∧ s = complementaryWallTime x E i j) := by
  rcases lt_trichotomy (w d i) (w d j) with h | h | h
  · rw [(complementaryWallLine_comparison x E s i j h).2.1]
    simp [h.ne]
  · rw [(complementaryWallLine_sameSlope x E s i j h).2]
    simp [h]
  · rw [eq_comm, (complementaryWallLine_comparison x E s j i h).2.1, ← complementaryWallTime_swap x E i j]
    simp [h.ne']

end ClassicalFPP.SectionFour