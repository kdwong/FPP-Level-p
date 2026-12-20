import ClassicalFPP.SectionFourZeroSplitProjection
import ClassicalFPP.SectionFourOriginalGradedLevi

/-! The explicit inner conjugation between the original compact and real split Cartans. -/

noncomputable section
open Matrix LieAlgebra
open scoped TensorProduct
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
variable (r : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "Idx" => Fin r ⊕ Fin r
local notation "Mat" => Matrix Idx Idx ℂ
local notation "H" => originalNativeFullCartan r
local notation "C" => originalNativeSymplecticMatrixCoordinates r

private def symplecticJElement : Matrix.symplecticGroup (Fin r) ℂ :=
  ⟨Matrix.J (Fin r) ℂ, SymplecticGroup.mem_iff'.mpr (by
    rw [Matrix.J_transpose, Matrix.neg_mul, Matrix.J_squared, neg_neg, Matrix.one_mul])⟩

/-- The actual symplectic inner conjugation taking the native Cartan
to the real split diagonal Cartan. -/
def zeroSplitCayley : Matrix.symplecticGroup (Fin r) ℂ :=
  symplecticJElement r * (symplecticCayleyElement (I := Fin r))⁻¹

private theorem zeroSplitCayley_matrix :
    (zeroSplitCayley r).val = Matrix.J (Fin r) ℂ * symplecticCayleyInverse (Fin r) := by
  change Matrix.J (Fin r) ℂ * ((symplecticCayleyElement (I := Fin r))⁻¹).val = _
  rw [SymplecticGroup.coe_inv']
  exact congrArg (fun M : Mat ↦ Matrix.J (Fin r) ℂ * M) symplecticCayley_nonsing_inv

private theorem zeroSplitCayley_inverse_matrix :
    ((zeroSplitCayley r)⁻¹).val = symplecticCayleyMatrix (Fin r) * (-Matrix.J (Fin r) ℂ) := by
  change ((symplecticJElement r * (symplecticCayleyElement (I := Fin r))⁻¹)⁻¹).val = _
  rw [_root_.mul_inv_rev, inv_inv]
  change symplecticCayleyMatrix (Fin r) * ((symplecticJElement r)⁻¹).val = _
  rw [SymplecticGroup.coe_inv']
  change symplecticCayleyMatrix (Fin r) * (Matrix.J (Fin r) ℂ)⁻¹ = _
  rw [Matrix.J_inv]

/-- The native matrix coordinates are related to the original real
matrix complexification by this literal symplectic inner conjugation. -/
theorem zeroSplit_native_matrix (X : g) :
    ((C).lie X).val = (zeroSplitCayley r).val * (symplecticComplexification X).val *
      ((zeroSplitCayley r)⁻¹).val := by
  change (symplecticPhaseLieEquiv (symplecticCayley (symplecticComplexification X))).val = _
  rw [symplecticPhaseLieEquiv_apply, symplecticNegativeTranspose_eq_J_conjugation,
    symplecticCayley_apply, zeroSplitCayley_matrix, zeroSplitCayley_inverse_matrix]
  simp only [Matrix.mul_assoc]

private def nativeCartanCoordinateLieHom : H →ₗ⁅ℂ⁆ (Fin r → ℂ) where
  toLinearMap := (originalNativeFullCartanCoordinates r).toLinearMap
  map_lie' := by
    intro x y
    have hz : ⁅x, y⁆ = 0 := Subtype.ext (originalNativeFullCartan_lie_eq_zero r x y)
    rw [hz]
    apply ((originalNativeFullCartanCoordinates r).map_zero).trans
    funext i
    change (0 : ℂ) = _ * _ - _ * _
    ring

/-- The same native Cartan coordinates, realized by genuine real split matrices. -/
def zeroSplitCartanLift : H →ₗ⁅ℂ⁆ zeroSplitParabolic r :=
  (zeroSplitCartanEmbedding r).comp (nativeCartanCoordinateLieHom r)

theorem zeroSplitCartanLift_projection (h : H) :
    zeroSplitProjection r (zeroSplitCartanLift r h) = originalNativeFullCartanCoordinates r h :=
  zeroSplitProjection_embedding r _

theorem zeroSplitCartanLift_conjugation (h : H) :
    ((C).lie (zeroSplitCartanLift r h : g)).val =
      (zeroSplitCayley r).val * ((C).lie h.val).val * ((zeroSplitCayley r)⁻¹).val := by
  rw [zeroSplit_native_matrix]
  have he : (symplecticComplexification (zeroSplitCartanLift r h : g)).val = ((C).lie h.val).val := by
    change (symplecticComplexification (symplecticComplexification.symm
      (symplecticLevi (Matrix.diagonal (originalNativeFullCartanCoordinates r h))))).val = _
    rw [LieEquiv.apply_symm_apply, symplecticLevi_diagonal_matrix, originalNativeFullCartan_matrix]
  rw [he]

/-- The real split Cartan in the original real symplectic Lie algebra. -/
def zeroRealSplitCartan (x : Fin r → ℝ) : LieAlgebra.Symplectic.sp (Fin r) ℝ :=
  ⟨Matrix.fromBlocks (Matrix.diagonal x) 0 0 (-Matrix.diagonal x), by
    change _ ∈ skewAdjointMatricesLieSubalgebra (Matrix.J (Fin r) ℝ)
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
    change (Matrix.fromBlocks (Matrix.diagonal x) 0 0 (-Matrix.diagonal x)).transpose *
      Matrix.J (Fin r) ℝ = Matrix.J (Fin r) ℝ *
        (-(Matrix.fromBlocks (Matrix.diagonal x) 0 0 (-Matrix.diagonal x)))
    simp only [Matrix.fromBlocks_transpose, Matrix.diagonal_transpose, Matrix.transpose_zero,
      Matrix.transpose_neg, Matrix.J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg, neg_zero, add_zero, zero_add]⟩

theorem zeroSplitCartanLift_real (x : Fin r → ℝ) :
    (zeroSplitCartanLift r (originalNativeFullCartanParameter r x) : g) =
      (1 : ℂ) ⊗ₜ[ℝ] zeroRealSplitCartan r x := by
  apply (symplecticComplexification (I := Fin r)).injective
  change symplecticComplexification (symplecticComplexification.symm
    (symplecticLevi (Matrix.diagonal (originalNativeFullCartanCoordinates r
      (originalNativeFullCartanParameter r x))))) = _
  rw [LieEquiv.apply_symm_apply, originalNativeFullCartanCoordinates_parameter]
  change symplecticLevi (Matrix.diagonal (fun i ↦ (x i : ℂ))) =
    symplecticComplexification ((1 : ℂ) ⊗ₜ[ℝ] zeroRealSplitCartan r x)
  rw [symplecticComplexification_tmul]
  apply Subtype.ext
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    simp [zeroRealSplitCartan, symplecticRealInclusion, symplecticLevi,
      symplecticLeviMatrix, Matrix.diagonal_apply, hij]

end ClassicalFPP.SectionFour
