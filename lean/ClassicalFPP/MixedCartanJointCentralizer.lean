import ClassicalFPP.SectionFourCentralCommonCartan

/-! Joint centralizers of diagonal Cartan elements.

The displayed separation condition is a precise hypothesis. Its
verification for the signed central contents is a subsequent result.
-/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.MixedCartanJointCentralizer

attribute [local instance] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Two diagonal functions separate the axes if their ordered pairs
of values distinguish every pair of distinct axes. -/
def Separates (v w : J → ℂ) : Prop :=
  ∀ p q : J, p ≠ q → v p ≠ v q ∨ w p ≠ w q

/-- An arbitrary matrix commuting with both separating diagonal
matrices is diagonal. -/
theorem isDiag_of_joint_commute (v w : J → ℂ) (hsep : Separates v w)
    (X : Matrix J J ℂ)
    (hv : X * Matrix.diagonal v = Matrix.diagonal v * X)
    (hw : X * Matrix.diagonal w = Matrix.diagonal w * X) :
    X.IsDiag := by
  intro p q hpq
  obtain h | h := hsep p q hpq
  · have he := congrArg (fun M : Matrix J J ℂ ↦ M p q) hv
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    have hz : (v q - v p) * X p q = 0 := by
      calc
        _ = X p q * v q - v p * X p q := by ring
        _ = 0 := sub_eq_zero.mpr he
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h.symm)
  · have he := congrArg (fun M : Matrix J J ℂ ↦ M p q) hw
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    have hz : (w q - w p) * X p q = 0 := by
      calc
        _ = X p q * w q - w p * X p q := by ring
        _ = 0 := sub_eq_zero.mpr he
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h.symm)

/-- The converse requires no separation hypothesis. -/
theorem joint_commute_of_isDiag (v w : J → ℂ) (X : Matrix J J ℂ)
    (hX : X.IsDiag) :
    X * Matrix.diagonal v = Matrix.diagonal v * X ∧
      X * Matrix.diagonal w = Matrix.diagonal w * X := by
  constructor <;> ext p q <;>
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] <;>
    by_cases hpq : p = q
  · subst q
    exact mul_comm _ _
  · rw [hX hpq, zero_mul, mul_zero]
  · subst q
    exact mul_comm _ _
  · rw [hX hpq, zero_mul, mul_zero]

/-- The joint centralizer of two separating diagonal matrices is
exactly the diagonal subalgebra, for every matrix size. -/
theorem joint_commute_iff_isDiag (v w : J → ℂ) (hsep : Separates v w)
    (X : Matrix J J ℂ) :
    (X * Matrix.diagonal v = Matrix.diagonal v * X ∧
      X * Matrix.diagonal w = Matrix.diagonal w * X) ↔ X.IsDiag := by
  constructor
  · rintro ⟨hv, hw⟩
    exact isDiag_of_joint_commute v w hsep X hv hw
  · exact joint_commute_of_isDiag v w X

end ClassicalFPP.MixedCartanJointCentralizer
