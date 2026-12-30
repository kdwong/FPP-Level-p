import AlgebraicFPP.UnitaryDeterminantTerms

/-! The determinant on a scalar compact line in the block principal series. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R V : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V]
  (ι : R →ₐ[ℂ] Module.End ℂ V) {n : ℕ}

variable {ι} {M : Matrix (Fin n) (Fin n) R} {T : Fin n → Fin n → Module.End ℂ V}
  {f : V →ₗ[ℂ] ℂ} {c : ℂ} {x : Fin n → ℂ} {v : V}

/-- The triangular evaluation of the determinant is the product of
the split parameters. The formula includes the empty matrix and
allows repeated and zero entries. -/
theorem evaluate (h : Columns ι M T) (hv : Scalar T c v)
    (he : Triangular ι M T f c x) :
    f (ι M.det v) = (∏ i, x i) * f v := by
  induction n with
  | zero => simp [Matrix.det_isEmpty]
  | succ n ih =>
    let A := M.submatrix Fin.succ Fin.succ
    let S := fun i j : Fin n ↦ T i.succ j.succ
    have h' : Columns ι A S := by
      intro i j a b
      simpa only [A,S,Matrix.submatrix_apply,Fin.succ_inj] using h i.succ j.succ a.succ b.succ
    have hv' : Scalar S c v := by
      intro i j
      simpa only [Fin.succ_inj] using hv i.succ j.succ
    have he' : Triangular ι A S f c (fun i ↦ x i.succ) := by
      intro i j hij w
      simpa only [A,S,Matrix.submatrix_apply,Fin.succ_inj,Fin.val_succ,Nat.succ_sub_succ_eq_sub] using
        he i.succ j.succ (Fin.succ_le_succ_iff.mpr hij) w
    have e := ih h' hv' he'
    rw [Matrix.det_succ_row_zero,map_sum,LinearMap.sum_apply,map_sum,Fin.sum_univ_succ,
      Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,initial_term h hv he]
    simp_rw [other_term h hv he]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Fin.prod_univ_succ]
    change (x 0 + n) * f (ι A.det v) + n * -f (ι A.det v) = _
    rw [e]
    ring

theorem nonzero (h : Columns ι M T) (hv : Scalar T c v)
    (he : Triangular ι M T f c x) (hx : ∀ i, x i ≠ 0) (hf : f v ≠ 0) :
    ι M.det v ≠ 0 := by
  intro h₀
  have hn := mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hx i) :
    (∏ i, x i) ≠ 0) hf
  exact hn ((evaluate h hv he).symm.trans (by rw [h₀,map_zero]))

end UnitaryDeterminant

end ClassicalFPP
