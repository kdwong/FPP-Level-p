import ClassicalFPP.HermitianInertia
import ClassicalFPP.DeformationNegativeWitness
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! The specified-type test in §3.1, in orthonormal compact coordinates. -/

noncomputable section
open Matrix Polynomial
open scoped ComplexOrder
namespace ClassicalFPP.UnitaryBlockDatum

abbrev Ray := Set.Ici (0 : ℝ)
abbrev origin : Ray := ⟨0, by simp⟩

/-- The Hermitian form on a full local isotypic space, possibly of dimension zero. -/
structure LocalForm where
  dim : ℕ
  gram : Matrix (Fin dim) (Fin dim) ℂ
  hermitian : gram.IsHermitian

def LocalForm.HasNegative (Q : LocalForm) :=
  ∃ v, matrixRealQuadratic Q.gram v < 0

/-- A normalized long operator on the compact isotypic space. The fixed
Levi operator may be singular. The map to the selected quotient identifies
the form at the initial parameter. -/
structure CompactRay (Q : LocalForm) where
  n : ℕ
  A : Ray → Matrix (Fin n) (Fin n) ℂ
  continuous : Continuous A
  hermitian : ∀ t, (A t).IsHermitian
  levi : Matrix (Fin n) (Fin n) ℂ
  complementary : Ray → Matrix (Fin n) (Fin n) ℂ
  factor : ∀ t, A t = complementary t * levi
  quotient : (Fin n → ℂ) →ₗ[ℂ] (Fin Q.dim → ℂ)
  pullback : ∀ v, matrixRealQuadratic Q.gram (quotient v) = matrixRealQuadratic (A origin) v

/-- Intertwining on the specified tensor, including the opposite
parameter. No assertion about the sign of the form is required. -/
theorem CompactRay.negative {Q : LocalForm} (R : CompactRay Q)
    (regular : ∀ t, (R.complementary t).det ≠ 0) (u v w : Fin R.n → ℂ) (hw : w ≠ 0)
    (action : ∀ t : Ray, R.A t *ᵥ (u + (t.val : ℂ) • w) = v - (t.val : ℂ) • w) :
    Q.HasNegative := by
  let : PreconnectedSpace Ray := Subtype.preconnectedSpace isPreconnected_Ici
  have rank (t : Ray) : (R.A t).rank = R.levi.rank := by
    rw [R.factor, Matrix.rank_mul_eq_right_of_det_ne_zero _ _ (regular t)]
  let a := -(star w ⬝ᵥ w).re
  let b := (star w ⬝ᵥ v).re - (star u ⬝ᵥ w).re
  let c := (star u ⬝ᵥ v).re
  have ha : a < 0 := neg_lt_zero.mpr (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hw)).1
  let f : ℝ[X] := C a * X ^ 2 + C b * X + C c
  have diag (t : Ray) : matrixRealQuadratic (R.A t) (u + (t.val : ℂ) • w) = f.eval t.val := by
    rw [matrixRealQuadratic_apply, action]
    simp only [f, a, b, c, star_add, star_smul, Complex.star_def, Complex.conj_ofReal,
      add_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, eval_add, eval_mul, eval_C,
      eval_pow, eval_X]
    ring
  obtain ⟨x, hx⟩ := exists_negative_at_zero_of_polynomial_diagonal
    (fun t ↦ matrixRealQuadratic (R.A t)) (fun t ↦ u + (t.val : ℂ) • w) f
    (by rw [show f.degree = 2 from degree_quadratic ha.ne]; decide)
    ((leadingCoeff_quadratic ha.ne).trans_lt ha) diag
    (fun t ↦ (hermitian_inertia_eq_of_preconnected R.A R.continuous R.hermitian
      _ rank t origin).2)
  exact ⟨R.quotient x, (R.pullback x).trans_lt hx⟩

end ClassicalFPP.UnitaryBlockDatum
