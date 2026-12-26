import ClassicalFPP.SectionSixSpinChevalleyPairing
import ClassicalFPP.SectionSixRealificationDeterminant

/-! The determinant square of the character constructed on the original
real unitary Spin pullback. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem spinTopVector_map (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ExteriorAlgebra.map (Matrix.toLin' A) (spinTopVector n) = A.det • spinTopVector n := by
  let b := Pi.basisFun ℂ (Fin n)
  let f := ExteriorAlgebra.ιMulti ℂ n (M := Fin n → ℂ)
  have hf : f = b.det.smulRight (f b) := by
    apply b.ext_alternating
    intro v hv
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective v (Finite.injective_iff_bijective.mp hv)
    change f (b ∘ σ) = (b.det (b ∘ σ)) • f b
    simp only [AlternatingMap.map_perm, Basis.det_self, smul_smul, one_smul]
    simp
  have hdet : b.det ((Matrix.toLin' A) ∘ b) = A.det := by
    rw [Pi.basisFun_det_apply]
    have hm : Matrix.of ((Matrix.toLin' A) ∘ b) = A.transpose := by
      ext i j
      simp [b, Pi.basisFun_apply, Matrix.transpose_apply]
    rw [hm, Matrix.det_transpose]
  rw [spinTopVector_eq_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
  have h := congrArg (fun F : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ]
      ExteriorAlgebra ℂ (Fin n → ℂ) ↦ F ((Matrix.toLin' A) ∘ b)) hf
  change f ((Matrix.toLin' A) ∘ b) = b.det ((Matrix.toLin' A) ∘ b) • f b at h
  rw [hdet] at h
  exact h

theorem realSpinUnitaryVacuumCharacter_square_det (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (s : realSpinUnitaryPullback n d) :
    (realSpinUnitaryVacuumCharacter n d hd s : ℂ) ^ 2 *
        ((realSpinUnitaryProjection n d s).val : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
  have h := spinChevalleyPairing_realSpin_invariant n d s.val 1 (spinTopVector n)
  simp only [realSpinUnitary_exterior_action n d hd s, map_one, spinTopVector_map,
    map_smul, LinearMap.smul_apply, smul_smul, spinChevalleyPairing_one_top] at h
  apply (algebraMap ℂ (ExteriorAlgebra ℂ (Fin n → ℂ))).injective
  rw [map_one, Algebra.algebraMap_eq_smul_one]
  convert h using 1 <;> congr 1 <;> ring

/-- The half-determinant character is the inverse of the actual vacuum
character, on the original real Spin inverse image of the unitary group. -/
def realSpinHalfDeterminant (n : ℕ) (d : Fin n → ℝ) (hd : ∀ i, d i ^ 2 = 1) :
    realSpinUnitaryPullback n d →* ℂˣ :=
  (realSpinUnitaryVacuumCharacter n d hd)⁻¹

theorem realSpinHalfDeterminant_square (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (s : realSpinUnitaryPullback n d) :
    (realSpinHalfDeterminant n d hd s : ℂ) ^ 2 =
      ((realSpinUnitaryProjection n d s).val : Matrix (Fin n) (Fin n) ℂ).det := by
  let ω : ℂ := realSpinUnitaryVacuumCharacter n d hd s
  have hω : ω ≠ 0 := Units.ne_zero _
  change (ω⁻¹) ^ 2 = _
  apply (mul_left_cancel₀ (pow_ne_zero 2 hω))
  rw [← mul_pow, mul_inv_cancel₀ hω, one_pow]
  exact (realSpinUnitaryVacuumCharacter_square_det n d hd s).symm

theorem realSpinHalfDeterminant_scalar_neg_one (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (s : realSpinUnitaryPullback n d)
    (hs : ((s : spinGroup (realUnitarySpinForm n d)) : CliffordAlgebra (realUnitarySpinForm n d)) = -1) :
    (realSpinHalfDeterminant n d hd s : ℂ) = -1 := by
  change (realSpinUnitaryVacuumCharacter n d hd s : ℂ)⁻¹ = -1
  rw [realSpinUnitaryVacuumCharacter_scalar_neg_one n d hd s hs]
  norm_num

theorem realSpinHalfDeterminant_norm (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ i, d i ^ 2 = 1) (s : realSpinUnitaryPullback n d) :
    ‖(realSpinHalfDeterminant n d hd s : ℂ)‖ = 1 := by
  have hD : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _ hi
    have h := hd i
    rw [hi] at h
    norm_num at h
  have hdet := unitary_signature_det_normSq (Matrix.diagonal d) hD (realSpinUnitaryProjection n d s)
  have h := congrArg (fun z : ℂ ↦ ‖z‖) (realSpinHalfDeterminant_square n d hd s)
  rw [norm_pow] at h
  rw [Complex.normSq_eq_norm_sq] at hdet
  have hn := norm_nonneg (realSpinHalfDeterminant n d hd s : ℂ)
  have hnd := norm_nonneg ((realSpinUnitaryProjection n d s).val : Matrix (Fin n) (Fin n) ℂ).det
  have hdet1 : ‖((realSpinUnitaryProjection n d s).val : Matrix (Fin n) (Fin n) ℂ).det‖ = 1 :=
    (sq_eq_one_iff.mp hdet).resolve_right (by intro hbad; linarith)
  rw [hdet1] at h
  exact (sq_eq_one_iff.mp h).resolve_right (by intro hbad; linarith)

end ClassicalFPP.SectionSix
