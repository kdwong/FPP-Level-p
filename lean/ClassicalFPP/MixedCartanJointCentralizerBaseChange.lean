import ClassicalFPP.MixedCartanJointCentralizer

/-! Joint diagonal centralizers over complex coordinate algebras. -/

noncomputable section

open Matrix

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.MixedCartanJointCentralizer

variable {J S : Type*} [Fintype J] [DecidableEq J]
  [CommRing S] [Algebra ℂ S]

/-- Two complex diagonal matrices with distinct joint weights have a
diagonal common centralizer over every complex algebra. -/
theorem isDiag_of_joint_commute_baseChange (v w : J → ℂ)
    (hsep : Separates v w) (X : Matrix J J S)
    (hv : X * Matrix.diagonal (fun i ↦ algebraMap ℂ S (v i)) =
      Matrix.diagonal (fun i ↦ algebraMap ℂ S (v i)) * X)
    (hw : X * Matrix.diagonal (fun i ↦ algebraMap ℂ S (w i)) =
      Matrix.diagonal (fun i ↦ algebraMap ℂ S (w i)) * X) :
    X.IsDiag := by
  intro p q hpq
  obtain h | h := hsep p q hpq
  · have he := congrArg (fun M : Matrix J J S ↦ M p q) hv
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    have hz : (v q - v p) • X p q = 0 := by
      rw [Algebra.smul_def, map_sub]
      calc
        _ = X p q * algebraMap ℂ S (v q) -
              algebraMap ℂ S (v p) * X p q := by ring
        _ = 0 := sub_eq_zero.mpr he
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h.symm)
  · have he := congrArg (fun M : Matrix J J S ↦ M p q) hw
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    have hz : (w q - w p) • X p q = 0 := by
      rw [Algebra.smul_def, map_sub]
      calc
        _ = X p q * algebraMap ℂ S (w q) -
              algebraMap ℂ S (w p) * X p q := by ring
        _ = 0 := sub_eq_zero.mpr he
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h.symm)

/-- Any two diagonal matrices over a commutative algebra commute. -/
theorem commute_of_isDiag (X Y : Matrix J J S)
    (hX : X.IsDiag) (hY : Y.IsDiag) : X * Y = Y * X := by
  rw [← hY.diagonal_diag]
  ext p q
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hpq : p = q
  · subst q
    exact mul_comm _ _
  · rw [hX hpq, zero_mul, mul_zero]

/-- An element fixing two separating diagonal elements fixes every
diagonal element. -/
theorem joint_commute_diagonal_baseChange (v w : J → ℂ)
    (hsep : Separates v w) (X Y : Matrix J J S)
    (hv : X * Matrix.diagonal (fun i ↦ algebraMap ℂ S (v i)) =
      Matrix.diagonal (fun i ↦ algebraMap ℂ S (v i)) * X)
    (hw : X * Matrix.diagonal (fun i ↦ algebraMap ℂ S (w i)) =
      Matrix.diagonal (fun i ↦ algebraMap ℂ S (w i)) * X)
    (hY : Y.IsDiag) : X * Y = Y * X :=
  commute_of_isDiag X Y
    (isDiag_of_joint_commute_baseChange v w hsep X hv hw) hY

private theorem conjugate_mul (E F X Y : Matrix J J S)
    (hEF : E * F = 1) :
    (F * X * E) * (F * Y * E) = F * (X * Y) * E := by
  calc
    _ = F * X * (E * F) * Y * E := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hEF]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- If two elements have separating diagonal coordinates in one basis,
every element commuting with both also commutes with every element
diagonal in that basis. The assertion holds over every complex algebra. -/
theorem joint_commute_of_conjugate_diagonal (v w : J → ℂ)
    (hsep : Separates v w)
    (E F X Y Z H : Matrix J J S)
    (hEF : E * F = 1)
    (hY : F * Y * E = Matrix.diagonal (fun i ↦ algebraMap ℂ S (v i)))
    (hZ : F * Z * E = Matrix.diagonal (fun i ↦ algebraMap ℂ S (w i)))
    (hH : (F * H * E).IsDiag)
    (hXY : X * Y = Y * X) (hXZ : X * Z = Z * X) :
    X * H = H * X := by
  have hy : (F * X * E) * Matrix.diagonal (fun i ↦ algebraMap ℂ S (v i)) =
      Matrix.diagonal (fun i ↦ algebraMap ℂ S (v i)) * (F * X * E) := by
    rw [← hY, conjugate_mul E F X Y hEF, conjugate_mul E F Y X hEF, hXY]
  have hz : (F * X * E) * Matrix.diagonal (fun i ↦ algebraMap ℂ S (w i)) =
      Matrix.diagonal (fun i ↦ algebraMap ℂ S (w i)) * (F * X * E) := by
    rw [← hZ, conjugate_mul E F X Z hEF, conjugate_mul E F Z X hEF, hXZ]
  have hc := joint_commute_diagonal_baseChange v w hsep
    (F * X * E) (F * H * E) hy hz hH
  rw [conjugate_mul E F X H hEF, conjugate_mul E F H X hEF] at hc
  have he := congrArg (fun M : Matrix J J S ↦ E * M * F) hc
  have hrecover (A : Matrix J J S) : E * (F * A * E) * F = A := by
    calc
      _ = (E * F) * A * (E * F) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hEF]; simp
  simpa only [hrecover] using he

end ClassicalFPP.MixedCartanJointCentralizer
