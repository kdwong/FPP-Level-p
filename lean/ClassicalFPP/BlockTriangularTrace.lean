import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Trace

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix

namespace ClassicalFPP.MatrixNormalization

attribute [local instance] LieRing.ofAssociativeRing

variable {𝕜 J α : Type*} [Field 𝕜] [Fintype J] [DecidableEq J] [LinearOrder α]

local notation "P[" b "]" => ↥(Matrix.blockTriangularSubalgebra 𝕜 𝕜 (b))

private def triangularProjection (b : J → α) : Matrix J J 𝕜 →ₗ[𝕜] P[b] where
  toFun M := ⟨fun i j ↦ if b j < b i then 0 else M i j,
    fun _ _ h ↦ by simp [h]⟩
  map_add' M N := by
    apply Subtype.ext
    ext i j
    by_cases h : b j < b i <;> simp [h]
  map_smul' c M := by
    apply Subtype.ext
    ext i j
    by_cases h : b j < b i <;> simp [h]

private theorem triangularProjection_incl (b : J → α) (X : P[b]) :
    triangularProjection b X.val = X := by
  apply Subtype.ext
  ext i j
  by_cases h : b j < b i
  · simpa [triangularProjection, h] using (X.property h).symm
  · simp [triangularProjection, h]

private theorem triangularProjection_single (b : J → α) (i j : J) :
    ((triangularProjection b (Matrix.single i j (1 : 𝕜)) : P[b]) : Matrix J J 𝕜) =
      if b j < b i then 0 else Matrix.single i j 1 := by
  ext k l
  rw [ite_apply, ite_apply]
  by_cases hk : i = k <;> by_cases hl : j = l <;>
    simp_all [triangularProjection, Matrix.single_apply]

/-- The adjoint trace on the original block triangular commutator algebra. -/
theorem trace_blockTriangular_ad (b : J → α) (X : P[b]) :
    LinearMap.trace 𝕜 P[b] (LieAlgebra.ad 𝕜 P[b] X) =
      ∑ ij : J × J, if b ij.2 < b ij.1 then 0 else X.val ij.1 ij.1 - X.val ij.2 ij.2 := by
  let R := triangularProjection (𝕜 := 𝕜) b
  let i : P[b] →ₗ[𝕜] Matrix J J 𝕜 :=
    (Matrix.blockTriangularSubalgebra 𝕜 𝕜 b).val.toLinearMap
  let D := LieAlgebra.ad 𝕜 P[b] X
  have hR : R.comp i = LinearMap.id := LinearMap.ext (triangularProjection_incl b)
  have h := LinearMap.trace_comp_comm' i (D.comp R)
  rw [LinearMap.comp_assoc, hR, LinearMap.comp_id] at h
  rw [h, LinearMap.trace_eq_matrix_trace 𝕜 (Matrix.stdBasis 𝕜 J J)]
  change (∑ ij : J × J, _) = _
  apply Finset.sum_congr rfl
  rintro ⟨j,k⟩ _
  have hb (M : Matrix J J 𝕜) : (Matrix.stdBasis 𝕜 J J).repr M (j,k) = M j k := by
    simp [Matrix.stdBasis, Pi.basisFun_repr]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hb, Matrix.stdBasis_eq_single]
  change ((X.val * ((R (Matrix.single j k 1) : P[b]) : Matrix J J 𝕜) -
    ((R (Matrix.single j k 1) : P[b]) : Matrix J J 𝕜) * X.val) j k) = _
  rw [show ((R (Matrix.single j k 1) : P[b]) : Matrix J J 𝕜) = _ from
    triangularProjection_single b j k]
  by_cases h : b k < b j <;> simp [h]

omit [LinearOrder α] in
theorem trace_matrix_ad (X : Matrix J J 𝕜) :
    LinearMap.trace 𝕜 (Matrix J J 𝕜) (LieAlgebra.ad 𝕜 (Matrix J J 𝕜) X) = 0 := by
  rw [LinearMap.trace_eq_matrix_trace 𝕜 (Matrix.stdBasis 𝕜 J J)]
  have hc (j k : J) :
      (LinearMap.toMatrix (Matrix.stdBasis 𝕜 J J) (Matrix.stdBasis 𝕜 J J)
        (LieAlgebra.ad 𝕜 (Matrix J J 𝕜) X)).diag (j,k) = X j j - X k k := by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    have hb (M : Matrix J J 𝕜) : (Matrix.stdBasis 𝕜 J J).repr M (j,k) = M j k := by
      simp [Matrix.stdBasis, Pi.basisFun_repr]
    rw [hb, Matrix.stdBasis_eq_single]
    change ((X * Matrix.single j k 1 - Matrix.single j k 1 * X) : Matrix J J 𝕜) j k = _
    simp
  rw [Matrix.trace, show (LinearMap.toMatrix (Matrix.stdBasis 𝕜 J J)
      (Matrix.stdBasis 𝕜 J J) (LieAlgebra.ad 𝕜 (Matrix J J 𝕜) X)).diag =
        (fun ij : J × J ↦ X ij.1 ij.1 - X ij.2 ij.2) from funext fun ⟨j,k⟩ ↦ hc j k,
    Fintype.sum_prod_type]
  simp [Finset.sum_sub_distrib, ← Finset.mul_sum, nsmul_eq_mul]

end ClassicalFPP.MatrixNormalization
