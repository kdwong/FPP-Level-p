import ClassicalFPP.SectionEightActiveProjection
import ClassicalFPP.SectionEightAreaIndex

/-! The inclusion columns for a pair of planes. -/
noncomputable section
open Matrix
open scoped Classical Matrix
namespace ClassicalFPP.SectionEight.Active
open Areas
local notation "J" => Areas.J
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n r δ : ℕ} (hd : n = 2*r + δ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The two standard basis columns in the $i$th plane. -/
def planeColumns (i : Fin r) : Matrix (Fin n) (Fin 2) ℂ :=
  Matrix.of fun j a ↦ if j = numbering hd (axis i a) then 1 else 0

theorem columns_overlap (i j : Fin r) :
    (planeColumns hd i)ᵀ * planeColumns hd j = if i = j then 1 else 0 := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [transpose_apply,planeColumns,Matrix.of_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,Equiv.apply_eq_iff_eq,axis,
    Sum.inl.injEq,Prod.mk.injEq]
  by_cases h : i = j <;> simp [h,Matrix.one_apply]

/-- The embedded symplectic form is the elementary alternating tensor. -/
theorem columns_area (i : Fin r) :
    planeColumns hd i * J * (planeColumns hd i)ᵀ =
      (basic (planeFirst hd i) (planeSecond hd i)).val := by
  ext a b
  simp [Matrix.mul_apply,Fin.sum_univ_two,planeColumns,numbering_first,numbering_second,
    Areas.J,basic,Matrix.single,eq_comm]
  split_ifs <;> simp_all <;> ring

/-- The columns of a pair of distinct planes form an orthogonal frame. -/
def pairFrame (i j : Fin r) (h : i ≠ j) : Frame (Fin n) where
  P := fromCols (planeColumns hd i) (planeColumns hd j)
  orthogonal := by
    rw [transpose_fromCols,fromRows_mul_fromCols,columns_overlap,columns_overlap,
      columns_overlap,columns_overlap,if_pos rfl,if_pos rfl,if_neg h,if_neg h.symm,
      Matrix.fromBlocks_one]

theorem pairFrame_form (i j : Fin r) (h : i ≠ j) :
    (pairFrame hd i j h).form =
      (basic (planeFirst hd i) (planeSecond hd i)).val +
      (basic (planeFirst hd j) (planeSecond hd j)).val := by
  simp only [Frame.form,pairFrame,Ω,transpose_fromCols,fromCols_mul_fromBlocks,
    Matrix.mul_zero,add_zero,zero_add,fromCols_mul_fromRows,columns_area]

/-- The difference of the forms is obtained by changing the sign on
the second plane. -/
def difference : Block := fromBlocks 1 0 0 (-1)

theorem pairFrame_difference (i j : Fin r) (h : i ≠ j) :
    let F := pairFrame hd i j h
    F.P * (difference * Ω) * F.Pᵀ =
      (basic (planeFirst hd i) (planeSecond hd i)).val -
      (basic (planeFirst hd j) (planeSecond hd j)).val := by
  intro F
  simp only [F,pairFrame,difference,Ω,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
    Matrix.neg_mul,Matrix.one_mul,zero_add,add_zero,transpose_fromCols,fromCols_mul_fromBlocks,
    Matrix.mul_neg,fromCols_mul_fromRows,columns_area,sub_eq_add_neg]

end ClassicalFPP.SectionEight.Active
