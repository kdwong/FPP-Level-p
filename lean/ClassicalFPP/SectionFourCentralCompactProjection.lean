import ClassicalFPP.SectionFourCentralCartanDecomposition
import ClassicalFPP.SectionFourOriginalCartanComparison

/-! The compact projection of the actual mixed Cartan into the
original compact Cartan. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

private abbrev thetaComplex :
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) ≃ₗ⁅ℂ⁆
      (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  complexificationLieEquiv (symplecticNegativeTranspose (ι := Fin n))

/-- The average of a common Cartan element and its image under the
original involution is exactly its original compact-rotation component. -/
theorem centralCommonCartan_theta_average (H : centralCommonCartan s hs) :
    let v : Fin n → ℂ :=
      (centralCommonCoordinates s hs H.val).val.toBlocks₁₁.diag
    (1 / 2 : ℂ) • (H.val + thetaComplex H.val) = centralAntiLift s hs v := by
  dsimp only
  let v : Fin n → ℂ :=
    (centralCommonCoordinates s hs H.val).val.toBlocks₁₁.diag
  let A := centralInvariantLift s hs v
  let B := centralAntiLift s hs v
  have hA : A ∈ centralComplexSplitSpan s hs := centralInvariantLift_mem_splitSpan s hs v
  have hθA : thetaComplex A = -A :=
    centralComplexSplitSpan_theta_neg s hs ⟨A, hA⟩
  have hθB : thetaComplex B = B := centralAntiLift_theta_fixed s hs v
  have hdecomp : H.val = A + B := centralCommonCartan_decomposition s hs H
  change (1 / 2 : ℂ) • (H.val + thetaComplex H.val) = B
  conv_lhs => rw [hdecomp, map_add, hθA, hθB]
  have hsum : A + B + (-A + B) = B + B := by abel
  rw [hsum, ← (two_smul ℂ B), smul_smul]
  norm_num

/-- The involution average lies in the original full compact Cartan,
not merely in the fixed subalgebra of the Cartan involution. -/
theorem centralCommonCartan_theta_average_mem_originalFullCartan
    (H : centralCommonCartan s hs) :
    (1 / 2 : ℂ) • (H.val + thetaComplex H.val) ∈
      originalNativeFullCartan n := by
  rw [centralCommonCartan_theta_average s hs H]
  unfold centralAntiLift
  apply add_mem
  · exact originalNativeParameterElement_mem_fullCartan n _
  · exact (originalNativeFullCartan n).smul_mem _
      (originalNativeParameterElement_mem_fullCartan n _)

/-- The involution-average map on the common Cartan. -/
def centralCommonCartan_averageLinear :
    (centralCommonCartan s hs) →ₗ[ℂ]
      (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  (1 / 2 : ℂ) • ((centralCommonCartan s hs).incl.toLinearMap +
    (thetaComplex (n := n)).toLinearMap.comp
      (centralCommonCartan s hs).incl.toLinearMap)

theorem centralCommonCartan_averageLinear_apply (H : centralCommonCartan s hs) :
    centralCommonCartan_averageLinear s hs H =
      (1 / 2 : ℂ) • (H.val + thetaComplex H.val) := rfl

/-- The average regarded as an element of the actual original full
compact Cartan. -/
def centralCommonCartan_fullCompact :
    (centralCommonCartan s hs) →ₗ[ℂ] (originalNativeFullCartan n) :=
  (centralCommonCartan_averageLinear s hs).codRestrict
    (originalNativeFullCartan n).toSubmodule
    (centralCommonCartan_theta_average_mem_originalFullCartan s hs)

/-- The compact projection required by SR–V, with codomain the actual
original compact Cartan used in the bottom-layer correspondence. -/
def centralCommonCartan_compactLift :
    (centralCommonCartan s hs) →ₗ[ℂ] (originalNativeCompactCartan n) :=
  (originalNativeCartanEquiv n).symm.toLinearMap.comp
    (centralCommonCartan_fullCompact s hs)

theorem centralCommonCartan_compactLift_include (H : centralCommonCartan s hs) :
    (((centralCommonCartan_compactLift s hs H : originalNativeCompactCartan n).val :
      (originalSymplecticCartanPair n).k) :
        ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) =
      (1 / 2 : ℂ) • (H.val + thetaComplex H.val) := by
  have he := originalNativeCartanEquiv_project n
    (centralCommonCartan_fullCompact s hs H)
  change (((centralCommonCartan_compactLift s hs H : originalNativeCompactCartan n).val :
      (originalSymplecticCartanPair n).k) :
        ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) =
      (centralCommonCartan_fullCompact s hs H).val at he
  exact he.trans (centralCommonCartan_averageLinear_apply s hs H)

end ClassicalFPP.SectionFour
