import ClassicalFPP.SphericalActiveScalarDiagonal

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


/-- Evaluation against a diagonal matrix which is scalar on each block. -/
def diagonalFunctional (T : Type) [Fintype T] [DecidableEq T] (c : I → ℂ) :
    Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ →ₗ[ℂ] ℂ where
  toFun X := (scalarBlocks T c * X).trace
  map_add' X Y := by rw [mul_add,Matrix.trace_add]
  map_smul' z X := by rw [mul_smul_comm,Matrix.trace_smul]; rfl

theorem diagonalFunctional_apply (c : I → ℂ) (X : Full) :
    diagonalFunctional T c X = ∑ a : J, c a.1 * X a a := by
  change Matrix.trace (Matrix.diagonal (fun a : J ↦ c a.1) * X) = _
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul]

theorem diagonalFunctional_single (c : I → ℂ) (a b : J) :
    diagonalFunctional T c (single a b 1) = if a = b then c a.1 else 0 := by
  change Matrix.trace (scalarBlocks T c * single a b 1) = _
  rw [Matrix.trace_mul_comm,Matrix.trace_single_mul,one_smul]
  by_cases h : a = b
  · subst b
    simp [scalarBlocks]
  · simp [scalarBlocks,Matrix.diagonal_apply,h,Ne.symm h]

theorem diagonalFunctional_blocks (c : I → ℂ) (X : Full) :
    diagonalFunctional T c X = ∑ i, c i * ∑ t : T, X (i,t) (i,t) := by
  rw [diagonalFunctional_apply,Fintype.sum_prod_type]
  simp only [Finset.mul_sum]

theorem diagonalFunctional_one (X : Full) :
    diagonalFunctional T (fun _ ↦ 1) X = Matrix.trace X := by
  rw [diagonalFunctional_apply]
  simp only [Matrix.trace,Matrix.diag_apply,one_mul]

theorem diagonalFunctional_lie (c : I → ℂ) (X Y : Full) :
    diagonalFunctional T c ⁅X,Y⁆ = Matrix.trace (⁅scalarBlocks T c,X⁆ * Y) := by
  let C := scalarBlocks T c
  change Matrix.trace (C * (X * Y - Y * X)) = Matrix.trace ((C * X - X * C) * Y)
  rw [mul_sub,sub_mul,Matrix.trace_sub,Matrix.trace_sub,← Matrix.mul_assoc,
    ← Matrix.mul_assoc C Y X,Matrix.trace_mul_cycle C Y X]

end ClassicalFPP.SectionNine.ActiveBlock
