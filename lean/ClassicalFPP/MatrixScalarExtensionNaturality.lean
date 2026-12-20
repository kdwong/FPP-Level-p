import ClassicalFPP.MatrixScalarExtension
import ClassicalFPP.CompactHeckeComodule

/-! Naturality and injectivity of scalar extension of matrix-valued maps. -/

noncomputable section

open Matrix
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP

variable {V B D I : Type*} [AddCommGroup V] [Module ℂ V]
  [CommRing B] [Algebra ℂ B] [CommRing D] [Algebra ℂ D]

/-- Applying a linear map to the scalar factor applies that map to
every scalar-extended matrix entry. -/
theorem matrixScalarExtension_coefficients
    (f : V →ₗ[ℂ] Matrix I I ℂ) (r : B →ₗ[ℂ] D) (t : V ⊗[ℂ] B) :
    matrixScalarExtension f (TensorProduct.map LinearMap.id r t) =
      (matrixScalarExtension f t).map r := by
  induction t using TensorProduct.induction_on with
  | zero => ext i j; simp
  | add t u ht hu =>
      simp only [map_add, ht, hu]
      ext i j
      exact (r.map_add _ _).symm
  | tmul v b =>
      rw [TensorProduct.map_tmul, LinearMap.id_apply,
        matrixScalarExtension_tmul, matrixScalarExtension_tmul]
      ext i j
      change r b * algebraMap ℂ D (f v i j) = r (b * algebraMap ℂ B (f v i j))
      simpa only [Algebra.smul_def, mul_comm] using (r.map_smul (f v i j) b).symm

/-- Contraction of the scalar-extended matrix recovers the original
linear map applied to the contracted vector. -/
theorem matrixScalarExtension_contraction
    (f : V →ₗ[ℂ] Matrix I I ℂ) (p : B →ₗ[ℂ] ℂ) (t : V ⊗[ℂ] B) :
    f (LinearMap.tensorComponent p t) = (matrixScalarExtension f t).map p := by
  induction t using TensorProduct.induction_on with
  | zero => ext i j; simp
  | add t u ht hu =>
      simp only [map_add, ht, hu]
      ext i j
      exact (p.map_add _ _).symm
  | tmul v b =>
      rw [LinearMap.tensorComponent_tmul, map_smul, matrixScalarExtension_tmul]
      ext i j
      change p b * f v i j = p (b * algebraMap ℂ B (f v i j))
      simpa only [Algebra.smul_def, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply,
        mul_comm] using (p.map_smul (f v i j) b).symm

/-- Scalar extension of an injective matrix-valued linear map remains
injective; no separation by algebraic group points is required. -/
theorem matrixScalarExtension_injective
    (f : V →ₗ[ℂ] Matrix I I ℂ) (hf : Function.Injective f) :
    Function.Injective (matrixScalarExtension f : V ⊗[ℂ] B →ₗ[ℂ] Matrix I I B) := by
  intro t u h
  apply CompactHecke.tensor_eq_of_components
  intro p
  apply hf
  rw [matrixScalarExtension_contraction, matrixScalarExtension_contraction, h]

end ClassicalFPP
