import ClassicalFPP.PolynomialLieCochainDifferential

noncomputable section

open Polynomial Matrix

namespace ClassicalFPP

/-- The polynomial of real parts of the coefficients of a complex polynomial. -/
def polynomialRealPart (p : ℂ[X]) : ℝ[X] :=
  p.sum fun n a ↦ monomial n a.re

/-- The polynomial of imaginary parts of the coefficients of a complex polynomial. -/
def polynomialImagPart (p : ℂ[X]) : ℝ[X] :=
  p.sum fun n a ↦ monomial n a.im

theorem polynomialRealPart_eval (p : ℂ[X]) (t : ℝ) :
    (polynomialRealPart p).eval t = (p.eval (t : ℂ)).re := by
  rw [polynomialRealPart, sum_def, eval_finsetSum, eval_eq_sum]
  simp only [sum_def, eval_monomial, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hpow : (t : ℂ) ^ n = ((t ^ n : ℝ) : ℂ) := (Complex.ofReal_pow t n).symm
  rw [Complex.mul_re, hpow, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem polynomialImagPart_eval (p : ℂ[X]) (t : ℝ) :
    (polynomialImagPart p).eval t = (p.eval (t : ℂ)).im := by
  rw [polynomialImagPart, sum_def, eval_finsetSum, eval_eq_sum]
  simp only [sum_def, eval_monomial, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hpow : (t : ℂ) ^ n = ((t ^ n : ℝ) : ℂ) := (Complex.ofReal_pow t n).symm
  rw [Complex.mul_im, hpow, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The real matrix of a complex linear map in real and imaginary
coordinates. -/
def complexMatrixReal {I J : Type*} (M : Matrix J I ℂ) :
    Matrix (Sum J J) (Sum I I) ℝ
  | Sum.inl j, Sum.inl i => (M j i).re
  | Sum.inl j, Sum.inr i => -(M j i).im
  | Sum.inr j, Sum.inl i => (M j i).im
  | Sum.inr j, Sum.inr i => (M j i).re

/-- Real and imaginary coordinates of a complex vector. -/
def complexVectorReal {I : Type*} (v : I → ℂ) : Sum I I → ℝ
  | Sum.inl i => (v i).re
  | Sum.inr i => (v i).im

theorem complexVectorReal_bijective {I : Type*} :
    Function.Bijective (complexVectorReal (I := I)) := by
  constructor
  · intro v w h
    funext i
    apply Complex.ext
    · exact congrFun h (Sum.inl i)
    · exact congrFun h (Sum.inr i)
  · intro x
    refine ⟨fun i ↦ ⟨x (Sum.inl i), x (Sum.inr i)⟩, ?_⟩
    funext i
    cases i <;> rfl

/-- The real block matrix acts as the original complex matrix on real and
imaginary coordinates. -/
theorem complexMatrixReal_mulVec {I J : Type*} [Fintype I]
    (M : Matrix J I ℂ) (v : I → ℂ) :
    complexMatrixReal M *ᵥ complexVectorReal v =
      complexVectorReal (M *ᵥ v) := by
  funext j
  cases j with
  | inl j =>
      simp [complexMatrixReal, complexVectorReal, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Complex.mul_re,
        Complex.re_sum, Finset.sum_sub_distrib]
      ring
  | inr j =>
      simp [complexMatrixReal, complexVectorReal, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Complex.mul_im,
        Complex.im_sum, Finset.sum_add_distrib]
      ring

/-- The real matrix attached to a complex polynomial matrix. -/
def polynomialMatrixReal {I J : Type*} (M : Matrix J I ℂ[X]) :
    Matrix (Sum J J) (Sum I I) ℝ[X]
  | Sum.inl j, Sum.inl i => polynomialRealPart (M j i)
  | Sum.inl j, Sum.inr i => -polynomialImagPart (M j i)
  | Sum.inr j, Sum.inl i => polynomialImagPart (M j i)
  | Sum.inr j, Sum.inr i => polynomialRealPart (M j i)

/-- Realification commutes with specialization at every real parameter. -/
theorem polynomialMatrixReal_eval {I J : Type*} (M : Matrix J I ℂ[X]) (t : ℝ) :
    (polynomialMatrixReal M).map (evalRingHom t) =
      complexMatrixReal (M.map (evalRingHom (t : ℂ))) := by
  ext j i
  cases j <;> cases i <;>
    simp [polynomialMatrixReal, complexMatrixReal,
      polynomialRealPart_eval, polynomialImagPart_eval]

end ClassicalFPP

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V]

/-- A fixed finite-dimensional cochain realization of the inducing
character deformation has a real polynomial differential matrix. -/
theorem exists_real_polynomial_characterTwist_differential_matrix
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (n : ℕ) (e₀ : Module.Basis I ℂ (Cochain L V n))
    (e₁ : Module.Basis J ℂ (Cochain L V (n + 1)))
    (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : L →ₗ⁅ℂ⁆ ℂ)
    (b : L →ₗ[ℂ] L →ₗ[ℂ] L) :
    ∃ M : Matrix (Sum J J) (Sum I I) ℝ[X], ∀ t : ℝ,
      M.map (evalRingHom t) =
        complexMatrixReal (LinearMap.toMatrix e₀ e₁
          (differential (characterTwistAt V σ χ (t : ℂ)).toLinearMap b n)) := by
  obtain ⟨N, hN⟩ := exists_polynomial_characterTwist_differential_matrix
    n e₀ e₁ σ χ b
  refine ⟨polynomialMatrixReal N, fun t ↦ ?_⟩
  rw [polynomialMatrixReal_eval, hN (t : ℂ)]

end ClassicalFPP.LieCochain
