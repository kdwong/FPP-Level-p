import ClassicalFPP.SectionFourCentralCartanChangeShears
import ClassicalFPP.SectionFourCentralCommonRootCoordinates
import ClassicalFPP.SectionFourSymplecticNoncompact

/-! The conjugating matrix of the actual native-to-mixed Cartan equivalence. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "M" => Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ
local notation "C" => centralCommonCoordinates s hs
local notation "N" => (originalNativeSymplecticMatrixCoordinates n).lie
local notation "E" => centralNativeFullCartanAmbientEquiv s hs

/-- The upper and lower square-zero matrices with block $B$ centralize
the symplectic grading with first block $D$ if $B$ anticommutes with $D$. -/
theorem symplecticShears_centralize_diagonal (d : Fin n → ℂ)
    (B : symmetricMatrices (Fin n))
    (hB : B.val * Matrix.diagonal d = -(Matrix.diagonal d * B.val)) :
    ⁅symplecticLevi (Matrix.diagonal d), symplecticUpper B⁆ = 0 ∧
      ⁅symplecticLevi (Matrix.diagonal d), symplecticLower B⁆ = 0 := by
  constructor
  · apply Subtype.ext
    change symplecticLeviMatrix (Matrix.diagonal d) * Matrix.fromBlocks 0 B.val 0 0 -
      Matrix.fromBlocks 0 B.val 0 0 * symplecticLeviMatrix (Matrix.diagonal d) = (0 : M)
    apply sub_eq_zero.mpr
    simp only [symplecticLeviMatrix, Matrix.diagonal_transpose, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, hB, neg_neg, neg_zero]
  · apply Subtype.ext
    change symplecticLeviMatrix (Matrix.diagonal d) * Matrix.fromBlocks 0 0 B.val 0 -
      Matrix.fromBlocks 0 0 B.val 0 * symplecticLeviMatrix (Matrix.diagonal d) = (0 : M)
    apply sub_eq_zero.mpr
    simp only [symplecticLeviMatrix, Matrix.diagonal_transpose, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, hB]

/-- The actual Cartan comparison in the original native symplectic
coordinates is conjugation by the matrix of the three shears. -/
theorem centralNativeFullCartanAmbientEquiv_matrix_intertwining (X : g) :
    let B := (centralPairedMatrix s hs).map (algebraMap ℝ ℂ)
    (N (E X)).val * mixedCartanChangeInNative B =
      mixedCartanChangeInNative B * (N X).val := by
  let B₀ := centralPairedMatrix s hs
  let B := B₀.map (algebraMap ℝ ℂ)
  let A := MixedCartanCoordinates.element B₀
    (centralPairedMatrix_transpose s hs) (centralPairedMatrix_square s hs)
  let P : M := (-Matrix.J (Fin n) ℂ) * symplecticCayleyInverse (Fin n)
  let P' : M := symplecticCayleyMatrix (Fin n) * Matrix.J (Fin n) ℂ
  have hPP : P' * P = 1 := by
    calc
      P' * P = symplecticCayleyMatrix (Fin n) *
          (Matrix.J (Fin n) ℂ * (-Matrix.J (Fin n) ℂ)) *
          symplecticCayleyInverse (Fin n) := by simp only [P', P, mul_assoc]
      _ = 1 := by
        rw [Matrix.mul_neg, Matrix.J_squared, neg_neg, mul_one, symplecticCayley_mul_inverse]
  have hA : A.val * (A⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel A)
  have hreal : (RealMixedCartan.change B₀).map (algebraMap ℝ ℂ) =
      (RealMixedCartan.coefficient : ℂ) • Matrix.fromBlocks 1 (-B) B 1 := by
    rw [RealMixedCartan.change, Matrix.map_smulₛₗ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ) _ (by
      intro x
      simp only [smul_eq_mul, map_mul])]
    rw [Matrix.fromBlocks_map, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_neg _ (map_neg (algebraMap ℝ ℂ))]
    rfl
  have hH : mixedCartanChangeInNative B = P * A.val := by
    dsimp only [A, P, mixedCartanChangeInNative]
    rw [MixedCartanCoordinates.element_matrix, hreal, mul_assoc]
  have hN (Y : g) : (N Y).val = P * (symplecticComplexification Y).val * P' := by
    change (symplecticPhaseLieEquiv (symplecticCayley (symplecticComplexification Y))).val = _
    rw [symplecticPhaseLieEquiv_apply, symplecticNegativeTranspose_eq_J_conjugation,
      symplecticCayley_apply]
    simp only [P, P', Matrix.neg_mul, Matrix.mul_neg, mul_assoc]
  let Y := E X
  have heq : C Y = N X := (C).apply_symm_apply (N X)
  have hC : (N X).val = (A⁻¹).val * (symplecticComplexification Y).val * A.val :=
    (congrArg Subtype.val heq).symm.trans
      (MixedCartanCoordinates.lieCoordinates_matrix B₀
        (centralPairedMatrix_transpose s hs) (centralPairedMatrix_square s hs)
        (symplecticComplexification Y))
  change (N Y).val * mixedCartanChangeInNative B =
    mixedCartanChangeInNative B * (N X).val
  rw [hH, hN Y, hC]
  calc
    _ = P * (symplecticComplexification Y).val * (P' * P) * A.val := by
      simp only [mul_assoc]
    _ = P * (symplecticComplexification Y).val * A.val := by rw [hPP, mul_one]
    _ = _ := by
      symm
      calc
        _ = P * (A.val * (A⁻¹).val) * (symplecticComplexification Y).val * A.val := by
          simp only [mul_assoc]
        _ = _ := by rw [hA, mul_one]

end ClassicalFPP.SectionFour
