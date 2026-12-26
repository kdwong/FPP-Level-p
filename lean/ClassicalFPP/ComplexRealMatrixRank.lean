import ClassicalFPP.PolynomialComplexRealification
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section

open Matrix Polynomial

namespace ClassicalFPP

private instance (I : Type*) : Module ℝ (I → ℂ) :=
  Module.restrictScalars ℝ ℂ (I → ℂ)

/-- Real and imaginary coordinates give a real linear equivalence. -/
def complexVectorRealLinearEquiv {I : Type*} :
    (I → ℂ) ≃ₗ[ℝ] (Sum I I → ℝ) :=
  LinearEquiv.ofBijective
    { toFun := complexVectorReal
      map_add' := by
        intro v w
        funext i
        cases i <;> simp [complexVectorReal]
      map_smul' := by
        intro t v
        funext i
        cases i <;> simp [complexVectorReal] }
    complexVectorReal_bijective

/-- The real block matrix and the complex matrix are intertwined by the
real coordinate equivalences. -/
theorem complexMatrixReal_intertwines {I J : Type*} [Fintype I]
    (M : Matrix J I ℂ) :
    (complexMatrixReal M).mulVecLin.comp
        (complexVectorRealLinearEquiv (I := I)).toLinearMap =
      (complexVectorRealLinearEquiv (I := J)).toLinearMap.comp
        (M.mulVecLin.restrictScalars ℝ) := by
  apply LinearMap.ext
  intro v
  exact complexMatrixReal_mulVec M v

/-- Realification doubles the rank of a complex matrix. -/
theorem complexMatrixReal_rank {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix J I ℂ) :
    (complexMatrixReal M).rank = 2 * M.rank := by
  let eI := complexVectorRealLinearEquiv (I := I)
  let eJ := complexVectorRealLinearEquiv (I := J)
  have hrange : LinearMap.range (complexMatrixReal M).mulVecLin =
      ((LinearMap.range M.mulVecLin).restrictScalars ℝ).map eJ.toLinearMap := by
    calc
      _ = LinearMap.range ((complexMatrixReal M).mulVecLin.comp eI.toLinearMap) := by
        symm
        exact LinearMap.range_comp_of_range_eq_top _ eI.range
      _ = LinearMap.range (eJ.toLinearMap.comp (M.mulVecLin.restrictScalars ℝ)) := by
        rw [complexMatrixReal_intertwines]
      _ = _ := by rw [LinearMap.range_comp, LinearMap.range_restrictScalars]
  rw [Matrix.rank, Matrix.rank, hrange, eJ.finrank_map_eq]
  exact finrank_real_of_complex (LinearMap.range M.mulVecLin)

/-- Each real specialization of a polynomial matrix has twice the rank
of the corresponding complex specialization. -/
theorem polynomialMatrixReal_rank_eval {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix J I ℂ[X]) (t : ℝ) :
    ((polynomialMatrixReal M).map (Polynomial.evalRingHom t)).rank =
      2 * (M.map (Polynomial.evalRingHom (t : ℂ))).rank := by
  rw [polynomialMatrixReal_eval, complexMatrixReal_rank]

end ClassicalFPP
