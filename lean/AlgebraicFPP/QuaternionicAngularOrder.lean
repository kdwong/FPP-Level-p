import AlgebraicFPP.AngularPairedSums
import AlgebraicFPP.QuaternionicLists
import ClassicalFPP.SectionNineShortRoots

/-! The angular grading coarsens the order of the compact parameter.
Vanishing entries of the partition give a single residual block. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionNine.TypeC
open PairedSums
variable {n : ℕ} (μ : Fin n → ℕ)
local notation "J" => Fin n ⊕ Fin n

def shiftedRow : Fin n → ℝ := fun i ↦ (μ i : ℝ) + 1

theorem shiftedRow_pos (i : Fin n) : 0 < shiftedRow μ i := by
  unfold shiftedRow
  positivity

theorem shiftedRow_antitone (h : Antitone μ) : Antitone (shiftedRow μ) := by
  intro i j hij
  exact add_le_add (Nat.cast_le.mpr (h hij)) le_rfl

private def flatten (x : ℝ) : ℝ := if x < -1 then x / 2 else if 1 < x then x / 2 else 0

private theorem flatten_mono : Monotone flatten := by
  intro x y h
  unfold flatten
  split_ifs <;> linarith

private theorem flatten_pos {x : ℝ} (hx : 0 < x) : flatten (x+1) = (x+1)/2 := by
  unfold flatten
  split_ifs <;> linarith

private theorem flatten_neg {x : ℝ} (hx : 0 < x) : flatten (-(x+1)) = -((x+1)/2) := by
  unfold flatten
  split_ifs <;> linarith

private theorem flatten_shifted (i : J) :
    flatten (signed (shiftedRow μ) i) = quaternionicGrading μ i := by
  rcases i with i|i <;> by_cases h : μ i = 0
  · norm_num [flatten,signed,shiftedRow,quaternionicGrading,h]
  · have h₁ : 0 < (μ i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    simp only [signed,Sum.elim_inl,shiftedRow,quaternionicGrading,if_neg h]
    exact flatten_pos h₁
  · norm_num [flatten,signed,shiftedRow,quaternionicGrading,h]
  · have h₁ : 0 < (μ i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    simp only [signed,Sum.elim_inr,Pi.neg_apply,shiftedRow,quaternionicGrading,if_neg h]
    exact flatten_neg h₁

theorem grading_of_shifted_order (i j : J)
    (h : signed (shiftedRow μ) j ≤ signed (shiftedRow μ) i) :
    quaternionicGrading μ j ≤ quaternionicGrading μ i := by
  rw [← flatten_shifted,← flatten_shifted]
  exact flatten_mono h

def shiftedCompactRow : Fin n → ℝ := fun i ↦ (μ i : ℝ) + 2 * ((n - i.val : ℕ) : ℝ)

theorem shiftedCompactRow_nonneg (i : Fin n) : 0 ≤ shiftedCompactRow μ i := by
  unfold shiftedCompactRow
  positivity

theorem shiftedCompactRow_antitone (h : Antitone μ) : Antitone (shiftedCompactRow μ) := by
  intro i j hij
  exact add_le_add (Nat.cast_le.mpr (h hij))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le_sub_left (show i.val ≤ j.val from hij) n)) (by norm_num))

end ClassicalFPP.SectionNine.TypeC
