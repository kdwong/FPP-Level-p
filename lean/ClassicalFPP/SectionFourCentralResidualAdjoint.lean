import ClassicalFPP.SectionFourCentralResidualCompactFrame
import ClassicalFPP.SectionFourCentralCommonRootMatrix

/-! The actual compact adjoint action of the residual signs in the
same common-Cartan coordinates used to count the roots. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

private theorem commuting_frame_conjugation
    {M : Type*} [Monoid M] (S Sinv D X : M)
    (hleft : Sinv * S = 1) (hright : S * Sinv = 1) (hcomm : S * D = D * S) :
    Sinv * (D * X * D) * S = D * (Sinv * X * S) * D := by
  have hi : Sinv * D = D * Sinv := calc
    _ = (Sinv * D) * (S * Sinv) := by rw [hright, mul_one]
    _ = Sinv * (D * S) * Sinv := by simp only [mul_assoc]
    _ = Sinv * (S * D) * Sinv := by rw [hcomm]
    _ = D * Sinv := by rw [← mul_assoc Sinv S, hleft, one_mul]
  calc
    _ = (Sinv * D) * X * (D * S) := by simp only [mul_assoc]
    _ = (D * Sinv) * X * (S * D) :=
      congrArg₂ (fun A B ↦ A * X * B) hi hcomm.symm
    _ = _ := by simp only [mul_assoc]

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "C" => centralCommonCoordinates s hs
local notation "P" => centralPairedMatrix s hs
local notation "p" => centralOrdinaryCompactComplexFiberPoint s hs

/-- The given full rational compact adjoint action is diagonal
conjugation in the actual common Cartan. -/
theorem centralResidualCompact_adjoint_matrix
    (F : centralOrdinaryCompactFiberGroups s hs ℂ)
    (hF : ∀ q : Fin (n - s), q.val < s → (F q).val = 1) (X : g) :
    let A := centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (F q).val)
    let D := Matrix.fromBlocks (Matrix.diagonal A.diag) 0 0 (Matrix.diagonal A.diag)
    ((C) (atPoint ((p) F) (centralOriginalOrdinaryAmbientPair s hs).adjoint X)).val =
      D * ((C) X).val * D := by
  let A := centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (F q).val)
  let D := Matrix.fromBlocks (Matrix.diagonal A.diag) 0 0 (Matrix.diagonal A.diag)
  let S₀ := MixedCartanCoordinates.element (P)
    (centralPairedMatrix_transpose s hs) (centralPairedMatrix_square s hs)
  let S := S₀.val
  let Sinv := (S₀⁻¹).val
  have hleft : Sinv * S = 1 := by
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one] using
      congrArg Subtype.val (inv_mul_cancel S₀)
  have hright : S * Sinv = 1 := by
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one] using
      congrArg Subtype.val (mul_inv_cancel S₀)
  have hcomm : S * D = D * S := centralResidualCompact_commonFrame_commute s hs F hF
  have htranspose : D.transpose = D := by
    simp only [D, Matrix.fromBlocks_transpose, Matrix.diagonal_transpose, Matrix.transpose_zero]
  rw [centralCommonCoordinates_matrix, centralOriginalOrdinaryAdjoint_atPoint_matrix,
    centralResidualCompact_point_matrix s hs F hF]
  change Sinv * (D * (symplecticComplexification X).val * D.transpose) * S =
    D * ((C) X).val * D
  rw [htranspose, centralCommonCoordinates_matrix]
  exact commuting_frame_conjugation S Sinv D (symplecticComplexification X).val hleft hright hcomm

end ClassicalFPP.SectionFour
