import AlgebraicFPP.Symplectic.FockOperators

noncomputable section
open Module
open scoped ComplexConjugate BigOperators Matrix
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ClassicalFPP.Oscillator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} [Fintype I] [DecidableEq I] {D : Type} [Fintype D] [DecidableEq D]
local notation "L" => I ⊕ I
local notation "M" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "G" => LieAlgebra.Symplectic.sp I ℂ
local notation "P" => MvPolynomial (I × D) ℂ
local notation "E" => Module.End ℂ (MvPolynomial (I × D) ℂ)

/-- Write the infinitesimal symplectic transformation as a symmetric quadratic form. -/
def pairing (X : G) : M := -X.val * Matrix.J I ℂ

theorem transpose_relation (X : G) :
    X.valᵀ * Matrix.J I ℂ = Matrix.J I ℂ * (-X.val) := by
  have h := X.property
  change X.val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℂ) at h
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at h
  exact h

theorem symplectic_relation (X : G) :
    Matrix.J I ℂ * X.valᵀ = -X.val * Matrix.J I ℂ := by
  have h := congrArg (fun A : M ↦ Matrix.J I ℂ * A * Matrix.J I ℂ)
    (transpose_relation X)
  simpa only [← Matrix.mul_assoc, Matrix.J_squared, neg_mul, one_mul, neg_neg,
    show ∀ A : M, A * Matrix.J I ℂ * Matrix.J I ℂ = -A from
      fun A ↦ by rw [Matrix.mul_assoc, Matrix.J_squared, mul_neg, mul_one]] using
        congrArg Neg.neg h

theorem pairing_transpose (X : G) : (pairing X)ᵀ = pairing X := by
  rw [pairing, Matrix.transpose_mul, Matrix.transpose_neg, Matrix.J_transpose,
    neg_mul, mul_neg, neg_neg, symplectic_relation]

theorem pairing_symm (X : G) (i j : L) : pairing X i j = pairing X j i :=
  congrArg (fun A : M ↦ A j i) (pairing_transpose X)

theorem pairing_mul (X : G) : pairing X * Matrix.J I ℂ = X.val := by
  rw [pairing, Matrix.mul_assoc, Matrix.J_squared, mul_neg, mul_one, neg_neg]

theorem pairing_lie (X Y : G) :
    pairing ⁅X,Y⁆ = X.val * pairing Y + pairing Y * X.valᵀ := by
  change -(X.val * Y.val - Y.val * X.val) * Matrix.J I ℂ =
    X.val * (-Y.val * Matrix.J I ℂ) + (-Y.val * Matrix.J I ℂ) * X.valᵀ
  rw [Matrix.mul_assoc (-Y.val), symplectic_relation, ← Matrix.mul_assoc]
  simp only [neg_mul, mul_neg, sub_mul, Matrix.mul_assoc]
  abel

/-- The first half of the symplectic basis acts by multiplication and the
second half acts by partial differentiation. -/
def variableOp (a : D) : L → E
  | Sum.inl i => create (i,a)
  | Sum.inr i => annihilate (i,a)

omit [Fintype I] [Fintype D] in
theorem variable_comm (a b : D) (i j : L) :
    ⁅variableOp a i, variableOp b j⁆ =
      if a = b then Matrix.J I ℂ i j • (1 : E) else 0 := by
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [variableOp, create_comm, Matrix.J, Matrix.fromBlocks]
    | inr j =>
      rw [← lie_skew]
      by_cases ha : a = b <;> by_cases hi : i = j <;>
        simp [variableOp, commutation, Matrix.J, Matrix.fromBlocks,
          ha, hi, eq_comm (a := b), eq_comm (a := j)]
      change -(1 : E) = (- (1 : ℂ)) • (1 : E)
      exact (neg_one_smul ℂ (1 : E)).symm
  | inr i =>
    cases j with
    | inl j =>
      by_cases ha : a = b <;> by_cases hi : i = j <;>
        simp [variableOp, commutation, Matrix.J, Matrix.fromBlocks, ha, hi]
    | inr j => simp [variableOp, annihilate_comm, Matrix.J, Matrix.fromBlocks]

theorem mul_commutator {R : Type} [Ring R] (x y z : R) :
    ⁅x*y,z⁆ = x * ⁅y,z⁆ + ⁅x,z⁆ * y := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

theorem commutator_mul {R : Type} [Ring R] (x y z : R) :
    ⁅x,y*z⁆ = ⁅x,y⁆ * z + y * ⁅x,z⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

def quadratic (a : D) (A : M) : E :=
  ∑ i, ∑ j, A i j • (variableOp a i * variableOp a j)

def infinitesimal (D : Type) [Fintype D] (X : G) :
    Module.End ℂ (MvPolynomial (I × D) ℂ) :=
  (1/2 : ℂ) • ∑ a : D, quadratic a (pairing X)

end ClassicalFPP.Oscillator
