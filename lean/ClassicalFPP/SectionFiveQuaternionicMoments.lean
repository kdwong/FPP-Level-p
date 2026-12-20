import ClassicalFPP.SectionFiveSphereMoments
import Mathlib.Analysis.Quaternion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Quaternionic second moments for the actual normalized spherical measure. -/

noncomputable section
open MeasureTheory Metric
open scoped Quaternion

namespace ClassicalFPP.SectionFive

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

instance endQuaternionStarModule : StarModule ℝ ℍ where
  star_smul r q := by simp [Quaternion.star_smul]

def endQuaternionBasis (a : Fin 4) : ℍ :=
  ⟨if a = 0 then 1 else 0, if a = 1 then 1 else 0,
    if a = 2 then 1 else 0, if a = 3 then 1 else 0⟩

def endQuaternion {d : ℕ} (z : EuclideanSpace ℝ (Fin d × Fin 4)) (i : Fin d) : ℍ :=
  ⟨z (i, 0), z (i, 1), z (i, 2), z (i, 3)⟩

theorem endQuaternion_expansion {d : ℕ} (z : EuclideanSpace ℝ (Fin d × Fin 4)) (i : Fin d) :
    endQuaternion z i = ∑ a, z (i, a) • endQuaternionBasis a := by
  ext <;> simp [endQuaternion, endQuaternionBasis, Fin.sum_univ_four]

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d × Fin 4)
local notation "S" => sphere (0 : E) 1

theorem endQuaternion_bilinear_moment {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (i j : Fin d) (B : ℍ →ₗ[ℝ] ℍ →ₗ[ℝ] F) :
    (∫ z : S, B (endQuaternion z i) (endQuaternion z j) ∂endSphereMeasure E) =
      if i = j then (4 * d : ℝ)⁻¹ • ∑ a, B (endQuaternionBasis a) (endQuaternionBasis a)
      else 0 := by
  let : Nonempty (Fin d) := ⟨i⟩
  have hex (z : S) : B (endQuaternion z i) (endQuaternion z j) =
      ∑ a, ∑ b, ((z : E) (i, a) * (z : E) (j, b)) •
        B (endQuaternionBasis a) (endQuaternionBasis b) := by
    simp only [endQuaternion_expansion, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp [mul_comm]
  have hi (a : Fin 4) :
      (∫ z : S, ∑ b, ((z : E) (i, a) * (z : E) (j, b)) •
        B (endQuaternionBasis a) (endQuaternionBasis b) ∂endSphereMeasure E) =
      ∑ b, (if (i, a) = (j, b) then (Fintype.card (Fin d × Fin 4) : ℝ)⁻¹ else 0) •
        B (endQuaternionBasis a) (endQuaternionBasis b) := by
    rw [integral_finsetSum _ (fun b _ ↦ endSphere_integrable (by fun_prop))]
    simp_rw [integral_smul_const, endSphere_second_moment]
  simp_rw [hex]
  rw [integral_finsetSum _ (fun a _ ↦ endSphere_integrable (by fun_prop))]
  simp_rw [hi]
  by_cases h : i = j
  · subst j
    simp [Fintype.card_prod, mul_comm, ← Finset.smul_sum]
  · simp [h]

attribute [local simp] QuaternionAlgebra.re_ofNat QuaternionAlgebra.imI_ofNat
  QuaternionAlgebra.imJ_ofNat QuaternionAlgebra.imK_ofNat

theorem endQuaternion_product_moment (i j : Fin d) :
    (∫ z : S, endQuaternion z i * endQuaternion z j ∂endSphereMeasure E) =
      if i = j then -((2 * d : ℝ)⁻¹) • (1 : ℍ) else 0 := by
  have h := endQuaternion_bilinear_moment i j (LinearMap.mul ℝ ℍ)
  change (∫ z : S, endQuaternion z i * endQuaternion z j ∂endSphereMeasure E) =
    if i = j then (4 * d : ℝ)⁻¹ • ∑ a, endQuaternionBasis a * endQuaternionBasis a else 0 at h
  have hs : ∑ a, endQuaternionBasis a * endQuaternionBasis a = (-2 : ℍ) := by
    simp only [Fin.sum_univ_four]
    ext <;> norm_num [endQuaternionBasis, Fin.ext_iff, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  rw [hs] at h
  rw [h]
  by_cases hij : i = j <;> simp only [hij, ↓reduceIte]
  · have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by have := i.isLt; omega)
    ext <;> simp
    field_simp
    ring

theorem endQuaternion_conjugate_moment (i j : Fin d) :
    (∫ z : S, endQuaternion z i * star (endQuaternion z j) ∂endSphereMeasure E) =
      if i = j then (d : ℝ)⁻¹ • (1 : ℍ) else 0 := by
  have h := endQuaternion_bilinear_moment i j
    ((LinearMap.mul ℝ ℍ).compl₂ (starLinearEquiv ℝ).toLinearMap)
  change (∫ z : S, endQuaternion z i * star (endQuaternion z j) ∂endSphereMeasure E) =
    if i = j then (4 * d : ℝ)⁻¹ • ∑ a, endQuaternionBasis a * star (endQuaternionBasis a) else 0 at h
  have hs : ∑ a, endQuaternionBasis a * star (endQuaternionBasis a) = (4 : ℍ) := by
    simp only [Fin.sum_univ_four]
    ext <;> norm_num [endQuaternionBasis, Fin.ext_iff, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  rw [hs] at h
  rw [h]
  by_cases hij : i = j <;> simp only [hij, ↓reduceIte]
  · ext <;> simp

theorem endQuaternion_normSq_moment (i : Fin d) :
    (∫ z : S, Quaternion.normSq (endQuaternion z i) ∂endSphereMeasure E) = (d : ℝ)⁻¹ := by
  have hs : ∑ a, innerₗ ℍ (endQuaternionBasis a) (endQuaternionBasis a) = 4 := by
    simp only [Fin.sum_univ_four, innerₗ_apply_apply, Quaternion.inner_self,
      Quaternion.normSq_def']
    norm_num [endQuaternionBasis, Fin.ext_iff]
  have h := endQuaternion_bilinear_moment i i (innerₗ ℍ)
  rw [hs] at h
  simp only [innerₗ_apply_apply, Quaternion.inner_self] at h
  simpa [mul_inv_rev] using h

end ClassicalFPP.SectionFive
