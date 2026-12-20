import ClassicalFPP.SplitSymplecticEndCasimir
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric

noncomputable section

open MvPolynomial
open scoped BigOperators

namespace ClassicalFPP.SplitSymplecticEnd

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "P" => MvPolynomial I ℂ

/-- The quadratic polynomial associated with an upper-right symmetric block. -/
def quadraticPolynomial (s : Matrix I I ℂ) : P :=
  ∑ a, ∑ b, C (s a b) * X a * X b

def tensorPolynomial (s : Matrix I I ℂ) (w : I → ℂ) (i : I) : P :=
  C (w i) * quadraticPolynomial s

/-- Evaluation on the specified real line, with the dual coordinate selected. -/
def activeEvaluation (i : I) (f : I → P) : ℂ :=
  eval (Pi.single i 1) (f i)

omit [DecidableEq I] in
theorem quadraticPolynomial_homogeneous (s : Matrix I I ℂ) :
    (quadraticPolynomial s).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun a _ => IsHomogeneous.sum _ _ _ fun b _ =>
    (isHomogeneous_C_mul_X (s a b) a).mul (isHomogeneous_X ℂ b)

theorem eval_quadraticPolynomial (s : Matrix I I ℂ) (i : I) :
    eval (Pi.single i 1) (quadraticPolynomial s) = s i i := by
  simp [quadraticPolynomial, Pi.single_apply, mul_ite]

theorem eval_pderiv_quadraticPolynomial (s : Matrix I I ℂ) (i a : I) :
    eval (Pi.single i 1) (pderiv a (quadraticPolynomial s)) = s a i + s i a := by
  simp [quadraticPolynomial, pderiv_X, Pi.single_apply,
    Finset.sum_add_distrib, mul_ite, ite_mul, add_comm]

theorem tensorPolynomial_evaluation (s : Matrix I I ℂ) (w : I → ℂ) (i : I) :
    activeEvaluation i (tensorPolynomial s w) = s i i * w i := by
  simp [activeEvaluation, tensorPolynomial, eval_quadraticPolynomial, mul_comm]

theorem tensorCasimir_evaluation (A : ℂ) (s : Matrix I I ℂ) (w : I → ℂ) (i : I) :
    activeEvaluation i (tensorCasimir A (tensorPolynomial s w)) =
      2 * A * s i i * w i - ∑ a, w a * (s a i + s i a) := by
  unfold activeEvaluation
  rw [tensorCasimir_eq]
  simp only [tensorPolynomial]
  rw [((quadraticPolynomial_homogeneous s).C_mul (w i)).sum_X_mul_pderiv]
  simp only [map_sub, map_mul, map_sum, map_nsmul, eval_C, eval_X,
    Pi.single_eq_same, eval_quadraticPolynomial, pderiv_C_mul, eval_pderiv_quadraticPolynomial,
    one_mul]
  simp only [nsmul_eq_mul]
  ring

/-- The differential of the determinant twist of the dual defining representation. -/
def determinantDualAction (A : ℂ) (M : Matrix I I ℂ) (w : I → ℂ) : I → ℂ :=
  (A * M.trace) • w - M.transpose.mulVec w

/-- The compact part $W_Y$ in Lemma 4.8, expressed without a separate sum off
the active line. Its active column is $-s_{ii}$ on the diagonal and $-2s_{ia}$ elsewhere. -/
def endCompactPart (i : I) (s : Matrix I I ℂ) : Matrix I I ℂ :=
  fun a b => if b = i then -2 * s i a + (if a = i then s i i else 0) else 0

theorem endCompactPart_trace (i : I) (s : Matrix I I ℂ) :
    (endCompactPart i s).trace = -s i i := by
  simp [endCompactPart, Matrix.trace, Matrix.diag]
  ring

theorem endCompactPart_dual_action (A : ℂ) (s : Matrix I I ℂ) (w : I → ℂ) (i : I) :
    determinantDualAction A (endCompactPart i s) w i =
      -(A + 1) * s i i * w i + 2 * ∑ a, s i a * w a := by
  have hm : (endCompactPart i s).transpose.mulVec w i =
      -2 * ∑ a, s i a * w a + s i i * w i := by
    simp [endCompactPart, Matrix.mulVec, dotProduct, add_mul, ite_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  change A * (endCompactPart i s).trace * w i - _ = _
  rw [endCompactPart_trace, hm]
  ring

/-- The compact-action identity used to obtain the end transition constant.
The derived-Levi term and its absence from the target are separate hypotheses
of the induced-representation application. -/
theorem compact_action_identity (A : ℂ) (s : Matrix I I ℂ) (hs : s.IsSymm)
    (w : I → ℂ) (i : I) :
    -determinantDualAction A (endCompactPart i s) w i + A * s i i * w i =
      activeEvaluation i (fun j => tensorCasimir A (tensorPolynomial s w) j + tensorPolynomial s w j) := by
  have he : activeEvaluation i (fun j =>
      tensorCasimir A (tensorPolynomial s w) j + tensorPolynomial s w j) =
      activeEvaluation i (tensorCasimir A (tensorPolynomial s w)) +
        activeEvaluation i (tensorPolynomial s w) := map_add _ _ _
  rw [he, tensorCasimir_evaluation, tensorPolynomial_evaluation, endCompactPart_dual_action]
  simp_rw [hs.apply i]
  have hsum : (∑ a, w a * (s i a + s i a)) = 2 * ∑ a, s i a * w a := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hsum]
  ring

end ClassicalFPP.SplitSymplecticEnd
