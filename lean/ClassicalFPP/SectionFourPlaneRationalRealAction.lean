import ClassicalFPP.SectionFourLemma47ComplexPlanePoints
import ClassicalFPP.SectionFourLemma47PlanePointSeparation
import ClassicalFPP.SectionFourPlaneDiscreteSeriesHermitian
import ClassicalFPP.SectionFourPlaneIsotropicBasis

/-! The rational plane action at the original real orthogonal points. -/

noncomputable section

open Matrix WithConv Langlands.RealCoveringGroups
open Langlands.ClassicalAndExceptionalGroups ClassicalFPP.RationalComodule
open scoped ComplexConjugate

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionFour.RealPlane

local notation "O" => planeOrthogonalCoordinateAlgebra
local notation "M" => planeOrthogonalGenericMatrix
local notation "S" => planeIsotropicChange
local notation "T" => planeIsotropicChangeInverse
local notation "K" => planeOriginalPlaneCompact

private def rotationUnit (t : ℝ) : ℂˣ := by
  let a := (Real.cos t : ℂ) + Complex.I * Real.sin t
  let b := (Real.cos t : ℂ) - Complex.I * Real.sin t
  have ht : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  have hab : a * b = 1 := by
    dsimp [a, b]
    calc
      _ = (Real.cos t : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sin t : ℂ) ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq, neg_one_mul, sub_neg_eq_add, ht]
  exact ⟨a, b, hab, mul_comm _ _ |>.trans hab⟩

private theorem rotation_isotropic_matrix (t : ℝ) :
    T * planeDiscreteCompactMatrix (planeDiscreteCircleRotation t) * S =
      planeOrthogonalDiagonalMatrix (rotationUnit t) := by
  rw [planeDiscreteCircleRotation_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sl2Rotation, planeOrthogonalDiagonalMatrix, rotationUnit, planeIsotropicChange,
      planeIsotropicChangeInverse, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.map_apply,
      Fin.sum_univ_two] <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

private theorem reflection_isotropic_matrix :
    T * planeDiscreteCompactMatrix planeOriginalPlaneReflection * S =
      planeOrthogonalIsotropicForm := by
  have h : planeDiscreteCompactMatrix planeOriginalPlaneReflection =
      (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) := by
    ext i j
    change (planeOriginalPlaneReflection.val.val i j : ℂ) = _
    rw [planeOriginalPlaneReflection_val]
    rfl
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [planeIsotropicChange, planeIsotropicChangeInverse, planeOrthogonalIsotropicForm,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.map_apply, Fin.sum_univ_two,
      Complex.I_sq] <;>
    ring_nf <;> norm_num [Complex.I_sq]

/-- Evaluation at the matrices of the actual real orthogonal plane
separates its complex coordinate algebra. -/
theorem planeOrthogonalRealPoints_separate (x y : O)
    (h : ∀ (p : O →ₐ[ℂ] ℂ) (g : K), (M).map p = T * planeDiscreteCompactMatrix g * S → p x = p y) :
    x = y := by
  have hInf : (Set.range fun t : ℝ ↦ (rotationUnit t : ℂ)).Infinite := by
    have hInj : Set.InjOn (fun t : ℝ ↦ (rotationUnit t : ℂ)) (Set.Icc 0 Real.pi) := by
      intro s hs t ht he
      apply Real.strictAntiOn_cos.injOn hs ht
      simpa only [rotationUnit, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] using congrArg Complex.re he
    exact ((Set.Icc_infinite Real.pi_pos).image hInj).mono (Set.image_subset_range _ _)
  apply planeOrthogonalBranchPoints_separate rotationUnit hInf
  intro s t
  cases s with
  | false =>
    apply h _ (planeDiscreteCircleRotation t * planeOriginalPlaneReflection)
    rw [planeOrthogonalBranchPoint, if_neg Bool.false_ne_true, planeOrthogonalPoint_mul_matrix,
      planeOrthogonalDiagonalPoint_matrix, planeOrthogonalReflectionPoint_matrix,
      ← rotation_isotropic_matrix, ← reflection_isotropic_matrix, map_mul]
    have hST : S * T = 1 := mul_eq_one_comm.mp planeIsotropicChange_inverse_mul
    simp only [mul_assoc, ← mul_assoc S T, hST, one_mul]
  | true =>
    apply h _ (planeDiscreteCircleRotation t)
    rw [planeOrthogonalBranchPoint, if_pos rfl, planeOrthogonalDiagonalPoint_matrix, rotation_isotropic_matrix]

private theorem rotation_point_action (k : ℕ) (hk : 0 < k) (t : ℝ) :
    atPoint (planeOrthogonalDiagonalPoint (rotationUnit t)) (planeDiscreteRationalCompact k hk) =
      planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t) := by
  apply Finsupp.lhom_ext
  rintro ⟨s, n⟩ c
  rw [← Finsupp.smul_single_one (s, n) c, map_smul, map_smul]
  congr 1
  change atPoint (planeOrthogonalDiagonalPoint (rotationUnit t)) (planeDiscreteRationalCompact k hk)
    (planeDiscreteBasis s n) = planeDiscreteCompactAction k hk (planeDiscreteCircleRotation t)
      (planeDiscreteBasis s n)
  rw [planeDiscreteRationalCompact_diagonal_basis]
  cases s
  · exact (planeDiscreteCompactAction_negative_circle k hk n t).symm
  · exact (planeDiscreteCompactAction_positive_circle k hk n t).symm

/-- Evaluation at an orthogonal matrix in the prescribed isotropic
coordinates agrees with the actual compact action of the original plane. -/
theorem planeRationalCompact_atPoint_realAction (k : ℕ) (hk : 0 < k)
    (p : O →ₐ[ℂ] ℂ) (g : K)
    (hp : (M).map p = T * planeDiscreteCompactMatrix g * S) :
    atPoint p (planeDiscreteRationalCompact k hk) = planeDiscreteCompactAction k hk g := by
  obtain ⟨t, hg | hg⟩ := planeDiscreteCircleRotation_or_reflection g
  · have he : p = planeOrthogonalDiagonalPoint (rotationUnit t) := by
      apply bilinearStabilizerCoordinate_ext ℂ planeOrthogonalIsotropicForm
      change (M).map p = (M).map (planeOrthogonalDiagonalPoint (rotationUnit t))
      rw [hp, hg, rotation_isotropic_matrix, planeOrthogonalDiagonalPoint_matrix]
    rw [he, hg, rotation_point_action]
  · let r := toConv planeOrthogonalReflectionPoint
    let d := toConv (planeOrthogonalDiagonalPoint (rotationUnit t))
    have hST : S * T = 1 := mul_eq_one_comm.mp planeIsotropicChange_inverse_mul
    have he : p = (r * d).ofConv := by
      apply bilinearStabilizerCoordinate_ext ℂ planeOrthogonalIsotropicForm
      change (M).map p = (M).map (r * d).ofConv
      rw [hp, hg, map_mul, planeOrthogonalPoint_mul_matrix]
      change _ = (M).map planeOrthogonalReflectionPoint *
        (M).map (planeOrthogonalDiagonalPoint (rotationUnit t))
      rw [planeOrthogonalReflectionPoint_matrix, planeOrthogonalDiagonalPoint_matrix,
        ← reflection_isotropic_matrix, ← rotation_isotropic_matrix]
      simp only [mul_assoc, ← mul_assoc S T, hST, one_mul]
    apply LinearMap.ext
    intro v
    rw [he, hg, atPoint_convMul, map_mul, Module.End.mul_apply]
    change atPoint planeOrthogonalReflectionPoint (planeDiscreteRationalCompact k hk)
      (atPoint (planeOrthogonalDiagonalPoint (rotationUnit t)) (planeDiscreteRationalCompact k hk) v) = _
    rw [rotation_point_action, planeDiscreteRationalCompact_reflection,
      planeDiscreteCompactAction_reflection_eq k hk]

end ClassicalFPP.SectionFour.RealPlane
