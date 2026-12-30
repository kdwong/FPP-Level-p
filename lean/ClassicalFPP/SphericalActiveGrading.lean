import ClassicalFPP.SphericalActiveScalarDiagonal
import ClassicalFPP.SphericalActiveParabolic
import ClassicalFPP.MatrixParabolic

/-! The diagonal projections resolve the standard split grading. -/
noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


def resolution (n : ℕ) (T : Type) [Fintype T] [DecidableEq T] :
    MatrixResolution (Fin (n+1)) (Fin (n+1) × T) where
  e := axis T
  total := axis_sum.symm

/-- The first diagonal block has height zero, and successive heights fall by one. -/
def height (j : I) : ℝ := -(j.val : ℝ)

def gradingMatrix (n : ℕ) (T : Type) [DecidableEq T] :
    Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ :=
  scalarBlocks T fun j ↦ (height j : ℂ)

theorem gradingMatrix_eq :
    gradingMatrix n T = ∑ i : I, (height i : ℂ) • axis T i := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases h : a = b
  · subst b
    simp [gradingMatrix,scalarBlocks,axis]
  · simp [gradingMatrix,scalarBlocks,axis,Matrix.diagonal_apply,h]

theorem grading :
    (resolution n T).Grading (gradingMatrix n T) height := by
  constructor
  · intro i
    change gradingMatrix n T * axis T i = (height i : ℂ) • axis T i
    ext a b
    rw [gradingMatrix,scalarBlocks,Matrix.diagonal_mul]
    by_cases h : a.1 = i
    · simp [h,Matrix.smul_apply]
    · simp [axis,Matrix.diagonal_apply,h]
  · intro i
    change axis T i * gradingMatrix n T = (height i : ℂ) • axis T i
    ext a b
    rw [gradingMatrix,scalarBlocks,Matrix.mul_diagonal]
    by_cases h : a = b
    · subst b
      by_cases hi : a.1 = i <;> simp [axis,hi]
    · simp [axis,Matrix.diagonal_apply,h]

theorem block_apply (X : Full) (i j : I) (a b : J) :
    (resolution n T).block i j X a b =
      if a.1 = i ∧ b.1 = j then X a b else 0 := by
  change (axis T i * X * axis T j) a b = _
  rw [axis,axis,Matrix.mul_diagonal,Matrix.diagonal_mul]
  split_ifs <;> simp_all

theorem height_lt (i j : I) : height i < height j ↔ j < i := by
  simp only [height,neg_lt_neg_iff,Nat.cast_lt,Fin.lt_def]

theorem upper_iff (X : Full) :
    (resolution n T).Upper height X ↔ X ∈ triangular n T := by
  constructor
  · intro h a b hab
    have he := h a.1 b.1 ((height_lt _ _).mpr (lt_of_not_ge hab))
    simpa [block_apply] using congrArg (fun M ↦ M a b) he
  · intro h i j hij
    ext a b
    rw [block_apply,Matrix.zero_apply]
    split
    · exact h a b (by
        obtain ⟨ha,hb⟩ := ‹a.1 = i ∧ b.1 = j›
        change ¬ a.1 ≤ b.1
        rw [ha,hb]
        exact not_le.mpr ((height_lt _ _).mp hij))
    · rfl

end ClassicalFPP.SectionNine.ActiveBlock
