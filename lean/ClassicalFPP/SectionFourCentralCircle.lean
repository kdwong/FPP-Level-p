import ClassicalFPP.SectionFourCentralMixedCartan
import ClassicalFPP.SectionFourCentralPlaneWeights
import ClassicalFPP.SectionFourOriginalCartanComparison

/-! The original paired compact direction in the real split frame. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The real diagonal coefficients of the rotation on a mirrored pair. -/
def centralCircleCoordinates {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  Pi.single i 1 - Pi.single i.rev 1

theorem centralPairedCartanDirection_parameter {n : ℕ} (i : Fin n) :
    centralPairedCartanDirection i = originalNativeCompactCartanParameter n (centralCircleCoordinates i) := by
  apply Subtype.ext
  apply (originalNativeCompactLieEquiv n).injective
  change originalNativeCompactLieEquiv n
    ((originalNativeCompactCartanBasis n i).val - (originalNativeCompactCartanBasis n i.rev).val) = _
  rw [map_sub, originalNativeCompactCartanBasis_matrix, originalNativeCompactCartanBasis_matrix]
  change Matrix.diagonal (Pi.single i (1 : ℂ)) - Matrix.diagonal (Pi.single i.rev (1 : ℂ)) =
    originalNativeCompactLieEquiv n
      ⟨originalNativeParameterElement n (centralCircleCoordinates i),
        originalNativeParameterElement_compact n (centralCircleCoordinates i)⟩
  rw [originalNativeCompactLieEquiv_parameter]
  ext a b
  by_cases hab : a = b
  · subst b
    simp only [centralCircleCoordinates, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      Pi.sub_apply, Pi.single_apply, Complex.ofReal_sub]
    split_ifs <;> norm_num
  · simp [Matrix.diagonal_apply, hab]

/-- The paired compact direction is exactly the imaginary multiple of
the original real rotation, with no additional scalar normalization. -/
theorem centralPairedCartanDirection_real_rotation {n : ℕ} (i : Fin n) :
    ((centralPairedCartanDirection i).val : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) =
      Complex.I ⊗ₜ[ℝ] originalRealCartanRotation n (centralCircleCoordinates i) := by
  rw [centralPairedCartanDirection_parameter]
  rfl

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

theorem centralCircleCoordinates_paired (i : Fin n) (hi : i.val < s) (k : Fin n) :
    centralCircleCoordinates i (centralPairedAxes s hs k) = -centralCircleCoordinates i k := by
  let σ := centralPairedAxes s hs
  have hpi : σ i = i.rev := by
    rw [centralPairedAxes_apply, if_pos (Or.inl hi)]
  have hpr : σ i.rev = i := by
    have hr : n - s ≤ i.rev.val := by simp only [Fin.val_rev]; omega
    rw [centralPairedAxes_apply, if_pos (Or.inr hr), Fin.rev_rev]
  have hki : σ k = i ↔ k = i.rev := by
    calc
      σ k = i ↔ σ k = σ i.rev := by rw [hpr]
      _ ↔ k = i.rev := σ.injective.eq_iff
  have hkr : σ k = i.rev ↔ k = i := by
    calc
      σ k = i.rev ↔ σ k = σ i := by rw [hpi]
      _ ↔ k = i := σ.injective.eq_iff
  change centralCircleCoordinates i (σ k) = -centralCircleCoordinates i k
  simp only [centralCircleCoordinates, Pi.sub_apply, Pi.single_apply, hki, hkr]
  ring

/-- In the actual real split frame, the original paired rotation acts
by the same real rotation on the positive and negative halves. -/
theorem centralCircle_real_split_frame (i : Fin n) (hi : i.val < s) :
    ((centralRealCartanChange s hs)⁻¹).val *
      (originalRealCartanRotation n (centralCircleCoordinates i)).val *
        (centralRealCartanChange s hs).val =
      let R := -(Matrix.diagonal (centralCircleCoordinates i) * centralPairedMatrix s hs)
      Matrix.fromBlocks R 0 0 R := by
  rw [centralRealCartanChange, RealMixedCartan.element_inverse]
  change RealMixedCartan.reverse (centralPairedMatrix s hs) *
      RealMixedCartan.compactElement (Matrix.diagonal (centralCircleCoordinates i)) *
        RealMixedCartan.change (centralPairedMatrix s hs) = _
  exact RealMixedCartan.conjugate_compact _ _ (centralPairedMatrix_square s hs)
    (centralPairedMatrix_diagonal_neg s hs _ (centralCircleCoordinates_paired s hs i hi))

end ClassicalFPP.SectionFour
