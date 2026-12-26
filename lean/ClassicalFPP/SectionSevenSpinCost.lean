import ClassicalFPP.SectionSevenHalfRow

/-! Comparison of the shifted norms on two genuine compact rows. -/

noncomputable section
open Module ClassicalFPP.SectionSix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionSeven

variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V]
  [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]

omit [DecidableEq I] in
theorem real_basis_expansion (e : Basis I ℂ V) (v : V) (hr : ∀ i, (e.repr v i).im = 0) :
    v = ∑ i, (e.repr v i).re • e i := by
  refine (e.sum_repr v).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  have h : ((e.repr v i).re : ℂ) = e.repr v i := Complex.ext rfl (by simp [hr])
  exact (congrArg (fun z : ℂ ↦ z • e i) h.symm).trans
    (IsScalarTower.algebraMap_smul ℂ (e.repr v i).re (e i))

theorem diagonal_norm (e : Basis I ℂ V) (B : LinearMap.BilinForm ℝ V)
    {c : ℝ} (h : ∀ i j, B (e i) (e j) = if i = j then c else 0)
    (v : V) (hr : ∀ i, (e.repr v i).im = 0) :
    B v v = c * ∑ i, (e.repr v i).re ^ 2 := by
  conv_lhs => rw [real_basis_expansion e v hr]
  rw [map_sum B,LinearMap.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum, h, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

variable {n ε : ℕ} {x y : Fin n → ℂ} {α β : Weight n}

def shiftEntry (ε : ℕ) (x : Fin n → ℂ) (i : Fin n) : ℂ :=
  x i + 2 * ((n - (i.val + 1) : ℕ) : ℂ) + ε

theorem SignedSpinRow.shiftEntry_real (hx : SignedSpinRow ε x α) (i : Fin n) :
    (shiftEntry ε x i).im = 0 := by
  unfold shiftEntry
  rcases hx.2 i with he | ⟨-, -, he⟩ <;> rw [he] <;> norm_num

theorem SignedSpinRow.shiftEntry_abs (hx : SignedSpinRow ε x α) (i : Fin n) :
    |(shiftEntry ε x i).re| = |(x i).re| + 2 * ((n - (i.val + 1) : ℕ) : ℝ) + ε := by
  unfold shiftEntry
  rcases hx.2 i with he | ⟨hε,hi,he⟩
  · have hp : 0 ≤ (x i).re := by rw [he]; norm_num; positivity
    have ha : (x i + 2 * ((n - (i.val + 1) : ℕ) : ℂ) + ε).re =
        (x i).re + 2 * ((n - (i.val + 1) : ℕ) : ℝ) + ε := by simp
    rw [ha,abs_of_nonneg hp,abs_of_nonneg (by positivity)]
  rw [hε,hi]
  simp

theorem SignedSpinRow.shiftEntry_le (hx : SignedSpinRow ε x α) (hy : SignedSpinRow ε y β)
    (i : Fin n) (hs : |(x i).re| = 1/2) :
    (shiftEntry ε x i).re ^ 2 ≤ (shiftEntry ε y i).re ^ 2 := by
  apply sq_le_sq.mpr
  rw [hx.shiftEntry_abs,hy.shiftEntry_abs,hs]
  have h : (1 : ℝ)/2 ≤ |(y i).re| := by
    have hp : (1 : ℝ)/2 ≤ |((β i : ℂ) + 1/2).re| := by
      apply le_trans _ (le_abs_self _)
      norm_num
    rcases hy.2 i with he | ⟨-, -, he⟩
    · rwa [he]
    rwa [he,Complex.neg_re,abs_neg]
  linarith

end ClassicalFPP.SectionSeven
