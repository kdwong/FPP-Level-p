import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The determinant under a rank-one change of two rows. -/
noncomputable section
open Matrix
namespace ClassicalFPP.ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 440000

variable {ι R : Type} [DecidableEq ι] [Fintype ι] [CommRing R]
  {A B : Matrix ι ι R} {s t u : R} {i j : ι}

private theorem update_of_agree (h : ∀ k, k ≠ i → B k = A k) (w : ι → R) :
    B.updateRow i w = A.updateRow i w := by
  ext k l
  by_cases hk : k = i
  · rw [hk,updateRow_self,updateRow_self]
  rw [updateRow_ne hk,updateRow_ne hk,h k hk]

theorem det_terminal (h : ∀ k, k ≠ i → B k = A k) (hr : s • B i = t • A i) :
    s * B.det = t * A.det := by
  calc
    _ = (B.updateRow i (s • B i)).det := by rw [det_updateRow_smul,updateRow_eq_self]
    _ = (A.updateRow i (t • A i)).det := by rw [hr,update_of_agree h]
    _ = _ := by rw [det_updateRow_smul,updateRow_eq_self]

private theorem det_one_row (hij : i ≠ j) (h : ∀ k, k ≠ i → B k = A k)
    (hr : s • B i = t • A i + u • A j) : s * B.det = t * A.det := by
  calc
    _ = (B.updateRow i (s • B i)).det := by rw [det_updateRow_smul,updateRow_eq_self]
    _ = (A.updateRow i (t • A i + u • A j)).det := by rw [hr,update_of_agree h]
    _ = _ := by
      rw [det_updateRow_add,det_updateRow_smul,det_updateRow_smul,updateRow_eq_self,
        det_updateRow_eq_zero hij.symm,mul_zero,add_zero]

/-- The two rows have constant sum. After replacing the second by this
sum, only the first row changes modulo the other rows. -/
theorem det_exchange (hij : i ≠ j) (h : ∀ k, k ≠ i → k ≠ j → B k = A k)
    (hs : B j + B i = A j + A i) (hr : s • B i = t • A i + u • (A j + A i)) :
    s * B.det = t * A.det := by
  rw [← det_updateRow_add_self B hij.symm,← det_updateRow_add_self A hij.symm]
  refine det_one_row (u := u) hij ?_ ?_
  · intro k hk
    by_cases he : k = j
    · rw [he,updateRow_self,updateRow_self,hs]
    rw [updateRow_ne he,updateRow_ne he,h k hk he]
  rw [updateRow_ne hij,updateRow_ne hij,updateRow_self]
  exact hr

end ClassicalFPP.ShiftedAlternant
