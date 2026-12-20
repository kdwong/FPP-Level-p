import ClassicalFPP.MixedCartanCoordinates
import ClassicalFPP.SectionFourCentralCircle
import ClassicalFPP.SectionFourCentralSplitSpace

/-! The actual common Cartan for the central symplectic datum. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable {n : ℕ}

def centralCommonCoordinates (s : ℕ) (hs : 2 * s ≤ n) :
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) ≃ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp (Fin n) ℂ :=
  MixedCartanCoordinates.coordinates (centralPairedMatrix s hs)
    (centralPairedMatrix_transpose s hs) (centralPairedMatrix_square s hs)

def centralCommonCartan (s : ℕ) (hs : 2 * s ≤ n) :
    LieSubalgebra ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  MixedCartanCoordinates.cartan (centralPairedMatrix s hs)
    (centralPairedMatrix_transpose s hs) (centralPairedMatrix_square s hs)

instance centralCommonCartan_isCartan (s : ℕ) (hs : 2 * s ≤ n) :
    (centralCommonCartan s hs).IsCartanSubalgebra :=
  MixedCartanCoordinates.cartan_isCartan _ _ _

variable (s : ℕ) (hs : 2 * s ≤ n)

theorem centralCommonCoordinates_realSplit (d : centralSplitFunctions s hs) :
    (centralCommonCoordinates s hs ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d)).val =
      Matrix.fromBlocks (Matrix.diagonal (fun i ↦ (d.val i : ℂ))) 0 0
        (-(Matrix.diagonal (fun i ↦ (d.val i : ℂ)))) := by
  rw [centralCommonCoordinates, MixedCartanCoordinates.coordinates_real_matrix]
  have hd : (Matrix.diagonal d.val).map (algebraMap ℝ ℂ) =
      Matrix.diagonal (fun i ↦ (d.val i : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal_apply, h]
  exact (MixedCartanCoordinates.conjugate_real_split _ _ _ _
    (centralPairedMatrix_diagonal_commute s hs d.val d.property)).trans (by rw [hd])

/-- The original compact parameter has the same diagonal coordinates
in the common Cartan. No rescaling of its roots is introduced. -/
theorem centralCommonCoordinates_parameter (l : Fin n → ℝ)
    (hl : ∀ i, l (centralPairedAxes s hs i) = -l i) :
    (centralCommonCoordinates s hs (originalNativeParameterElement n l)).val =
      Matrix.fromBlocks (Matrix.diagonal (fun i ↦ (l i : ℂ))) 0 0
        (-(Matrix.diagonal (fun i ↦ (l i : ℂ)))) := by
  rw [centralCommonCoordinates, originalNativeParameterElement,
    MixedCartanCoordinates.coordinates_tmul_matrix]
  change Complex.I • (_ * (RealMixedCartan.compactElement (Matrix.diagonal l)).map
    (algebraMap ℝ ℂ) * _) = _
  rw [MixedCartanCoordinates.conjugate_real_compact _ _ _ _
    (centralPairedMatrix_diagonal_neg s hs l hl)]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    by_cases h : i = j <;>
    simp [Matrix.fromBlocks, Matrix.diagonal_apply, h] <;>
    simp only [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]

theorem centralRealSplit_mem_commonCartan (d : centralSplitFunctions s hs) :
    (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d ∈ centralCommonCartan s hs := by
  change (centralCommonCoordinates s hs ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d)).val.IsDiag
  rw [centralCommonCoordinates_realSplit, Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
  exact Matrix.isDiag_diagonal _

/-- Each real split direction is in the negative eigenspace of the
original Cartan involution. -/
theorem centralRealSplit_theta (d : centralSplitFunctions s hs) :
    complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n))
      ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d) =
        -((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d) := by
  rw [complexificationLieEquiv_tmul]
  have h : symplecticNegativeTranspose (centralRealSplitLinear s hs d) =
      -(centralRealSplitLinear s hs d) := by
    apply Subtype.ext
    change -((centralRealSplitLinear s hs d).val.transpose) =
      -(centralRealSplitLinear s hs d).val
    rw [centralRealSplitLinear_transpose]
  rw [h, TensorProduct.tmul_neg]

theorem centralParameter_mem_commonCartan (l : Fin n → ℝ)
    (hl : ∀ i, l (centralPairedAxes s hs i) = -l i) :
    originalNativeParameterElement n l ∈ centralCommonCartan s hs := by
  change (centralCommonCoordinates s hs (originalNativeParameterElement n l)).val.IsDiag
  rw [centralCommonCoordinates_parameter s hs l hl,
    Matrix.diagonal_neg, Matrix.fromBlocks_diagonal]
  exact Matrix.isDiag_diagonal _

/-- The original compact parameter is fixed by the Cartan involution. -/
theorem centralParameter_theta (l : Fin n → ℝ) :
    complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n))
      (originalNativeParameterElement n l) = originalNativeParameterElement n l := by
  rw [originalNativeParameterElement, complexificationLieEquiv_tmul]
  have h : symplecticNegativeTranspose (originalRealCartanRotation n l) =
      originalRealCartanRotation n l := by
    apply Subtype.ext
    exact originalRealCartanRotation_skew n l
  rw [h]

/-- The compact content parameter of the central normal form belongs
to the same actual Cartan as all the constructed real split directions. -/
theorem centralNormalParameter_mem_commonCartan {j b : ℕ} (mu : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    originalNativeParameterElement n (fun i ↦ (signedContent mu i : ℝ)) ∈
      centralCommonCartan s hs := by
  apply centralParameter_mem_commonCartan
  intro i
  exact_mod_cast central_normal_content_paired_neg s hs mu hlen hform i

/-- Each original paired compact direction retains its original
circle coordinates in the common Cartan. -/
theorem centralPairedDirection_commonCoordinates (i : Fin n) (hi : i.val < s) :
    (centralCommonCoordinates s hs (centralPairedCartanDirection i).val).val =
      Matrix.fromBlocks (Matrix.diagonal (fun k ↦ (centralCircleCoordinates i k : ℂ))) 0 0
        (-(Matrix.diagonal (fun k ↦ (centralCircleCoordinates i k : ℂ)))) := by
  rw [centralPairedCartanDirection_parameter]
  exact centralCommonCoordinates_parameter s hs _ (centralCircleCoordinates_paired s hs i hi)

end ClassicalFPP.SectionFour
