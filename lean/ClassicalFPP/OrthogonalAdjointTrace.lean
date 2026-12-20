import ClassicalFPP.BlockTriangularTrace
import Mathlib.Algebra.Lie.Classical

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Matrix

namespace ClassicalFPP.MatrixNormalization

attribute [local instance] LieRing.ofAssociativeRing

variable {𝕜 J : Type*} [Field 𝕜] [CharZero 𝕜] [Fintype J] [DecidableEq J]

local notation "S[" J "," 𝕜 "]" => ↥(LieAlgebra.Orthogonal.so (J) (𝕜))

private def skewProjection : Matrix J J 𝕜 →ₗ[𝕜] S[J,𝕜] where
  toFun M := ⟨(2 : 𝕜)⁻¹ • (M - Mᵀ), (LieAlgebra.Orthogonal.mem_so J 𝕜 _).mpr (by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.neg_apply, smul_eq_mul]
    ring)⟩
  map_add' M N := by
    apply Subtype.ext
    change (2 : 𝕜)⁻¹ • ((M + N) - (M + N)ᵀ) =
      (2 : 𝕜)⁻¹ • (M - Mᵀ) + (2 : 𝕜)⁻¹ • (N - Nᵀ)
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.add_apply, smul_eq_mul]
    ring
  map_smul' c M := by
    apply Subtype.ext
    change (2 : 𝕜)⁻¹ • ((c • M) - (c • M)ᵀ) = c • ((2 : 𝕜)⁻¹ • (M - Mᵀ))
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

private theorem skewProjection_incl (X : S[J,𝕜]) : skewProjection X.val = X := by
  apply Subtype.ext
  change (2 : 𝕜)⁻¹ • (X.val - X.valᵀ) = X.val
  rw [(LieAlgebra.Orthogonal.mem_so J 𝕜 _).mp X.property, sub_neg_eq_add,
    ← two_smul 𝕜 X.val, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0), one_smul]

/-- The adjoint trace of the original skew-matrix Lie algebra is zero. -/
theorem trace_orthogonal_ad (X : S[J,𝕜]) :
    LinearMap.trace 𝕜 S[J,𝕜] (LieAlgebra.ad 𝕜 S[J,𝕜] X) = 0 := by
  let R := skewProjection (𝕜 := 𝕜) (J := J)
  let i := (LieAlgebra.Orthogonal.so J 𝕜).incl.toLinearMap
  let D := LieAlgebra.ad 𝕜 S[J,𝕜] X
  have hR : R.comp i = LinearMap.id := LinearMap.ext skewProjection_incl
  have h := LinearMap.trace_comp_comm' i (D.comp R)
  rw [LinearMap.comp_assoc, hR, LinearMap.comp_id] at h
  rw [h, LinearMap.trace_eq_matrix_trace 𝕜 (Matrix.stdBasis 𝕜 J J)]
  change (∑ ij : J × J, _) = 0
  apply Finset.sum_eq_zero
  rintro ⟨j,k⟩ _
  have hb (M : Matrix J J 𝕜) : (Matrix.stdBasis 𝕜 J J).repr M (j,k) = M j k := by
    simp [Matrix.stdBasis, Pi.basisFun_repr]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hb, Matrix.stdBasis_eq_single]
  have hz (a : J) : X.val a a = 0 := by
    have ha := congrArg (fun M : Matrix J J 𝕜 ↦ M a a)
      ((LieAlgebra.Orthogonal.mem_so J 𝕜 _).mp X.property)
    change X.val a a = -X.val a a at ha
    have htwo : (2 : 𝕜) * X.val a a = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp ha
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  change ((X.val * ((2 : 𝕜)⁻¹ • (Matrix.single j k 1 - (Matrix.single j k 1)ᵀ)) -
    ((2 : 𝕜)⁻¹ • (Matrix.single j k 1 - (Matrix.single j k 1)ᵀ)) * X.val) : Matrix J J 𝕜) j k = 0
  by_cases hjk : j = k
  · subst k
    simp
  · simp [Matrix.transpose_single, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul, hjk, Ne.symm hjk, hz]

end ClassicalFPP.MatrixNormalization
