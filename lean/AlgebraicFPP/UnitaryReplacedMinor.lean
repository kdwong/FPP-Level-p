import SharedGK.Modules.Basic

/-! The signed cofactor identity for the determinant calculation. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type} [CommRing R] {n : ℕ}

/-- In a cofactor expansion along the first row, replacing the
surviving first column of a noninitial minor by the deleted column
cancels the first cofactor, with its sign. -/
theorem replaced_minor [NeZero n] (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (j : Fin n) :
    (-1 : R) ^ j.succ.val *
      ((M.submatrix Fin.succ j.succ.succAbove).updateCol 0
        (fun i ↦ M i.succ j.succ)).det =
      -(M.submatrix Fin.succ Fin.succ).det := by
  let X := M.updateRow 0 (fun k ↦ if k = j.succ then 1 else 0)
  let Y := X.updateCol 0 (fun i ↦ X i j.succ)
  have hz : Y.det = 0 := Matrix.det_updateCol_eq_zero (Fin.succ_ne_zero j)
  have he : Y.submatrix Fin.succ Fin.succ = M.submatrix Fin.succ Fin.succ := by
    ext i k
    simp [Y,X]
  have hf : Y.submatrix Fin.succ j.succ.succAbove =
      (M.submatrix Fin.succ j.succ.succAbove).updateCol 0 (fun i ↦ M i.succ j.succ) := by
    ext i k
    simp only [Y,X,submatrix_apply,updateCol_apply,updateRow_ne (Fin.succ_ne_zero i),
      Fin.succAbove_eq_zero_iff (Fin.succ_ne_zero j)]
  have h₀ : Y 0 0 = 1 := by simp [Y,X]
  have h₁ (k : Fin n) : Y 0 k.succ = if k = j then 1 else 0 := by simp [Y,X]
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.succAbove_zero,h₀,he,
    Finset.sum_eq_single j] at hz
  · rw [hf,h₁,if_pos rfl] at hz
    simp only [Fin.val_zero,pow_zero,one_mul,mul_one] at hz
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)
  · intro k _ hk
    rw [h₁,if_neg hk,mul_zero,zero_mul]
  · simp

end UnitaryDeterminant

end ClassicalFPP
