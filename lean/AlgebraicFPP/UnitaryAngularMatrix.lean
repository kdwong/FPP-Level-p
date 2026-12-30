import AlgebraicFPP.UnitaryAngularIntegrality
import ClassicalFPP.SectionFourUnitaryCartanDeterminant

/-! Change of basis for the angular character and its split diagonal. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q

/-- The angular weight as a diagonal matrix in the defining basis. -/
def angularMatrix (d : UnitaryBlockDatum p q) : M :=
  diagonal fun i ↦ (d.angularWeight (finSumFinEquiv.symm i) : ℂ)

theorem angular_matrix (d : UnitaryBlockDatum p q) :
    angularMatrix d =
      diagonal (fun i ↦ (d.leviContent (d.coordinateBlock i) : ℂ)) +
      diagonal (fun i ↦ ((d.block (d.coordinateBlock i)).orientationOffset : ℂ)) *
        unitarySignatureMatrix p q := by
  apply Matrix.ext
  intro i j
  rw [Matrix.add_apply,diagonal_mul]
  obtain ⟨i|i,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)).surjective i <;>
    obtain ⟨j|j,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)).surjective j <;>
    simp only [angularMatrix,diagonal_apply,UnitaryBlockDatum.angularWeight,
      UnitaryBlockDatum.coordinateBlock,unitarySignatureMatrix,unitaryBlockDiagonal,
      submatrix_apply,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq,
      fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      Matrix.zero_apply,Matrix.neg_apply,one_apply,Sum.elim_inl,Sum.elim_inr,
      Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,Complex.ofReal_add,Complex.ofReal_sub] <;>
    split_ifs <;> first | contradiction | ring

theorem conjugate_block_scalar (f : Fin d.length → ℂ) :
    (Q.splitBasis : M)⁻¹ * diagonal (fun i ↦ f (d.coordinateBlock i)) *
        (Q.splitBasis : M) = diagonal (fun i ↦ f (Q.order i).1) := by
  have h : diagonal (fun i ↦ f (d.coordinateBlock i)) * (Q.splitBasis : M) =
      (Q.splitBasis : M) * diagonal (fun i ↦ f (Q.order i).1) := by
    ext i j
    rw [diagonal_mul,mul_diagonal]
    by_cases he : d.coordinateBlock i = (Q.order j).1
    · rw [he,mul_comm]
    rw [Q.support i j he,mul_zero,zero_mul]
  rw [mul_assoc,h,← mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp Q.splitBasis.isUnit),one_mul]

open private ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul
  from ClassicalFPP.SectionFourUnitaryCartanDeterminant

theorem split_angular_matrix :
    (Q.splitBasis : M)⁻¹ * angularMatrix d * (Q.splitBasis : M) =
      diagonal (fun i ↦ (d.leviContent (Q.order i).1 : ℂ)) +
        diagonal (fun i ↦ ((d.block (Q.order i).1).orientationOffset : ℂ)) *
          d.splitGram Q.order := by
  rw [angular_matrix,mul_add,add_mul,← ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul,
    Q.conjugate_block_scalar (fun k ↦ (d.leviContent k : ℂ)),
    Q.conjugate_block_scalar (fun k ↦ ((d.block k).orientationOffset : ℂ)),
    Matrix.inv_eq_left_inv Q.orthonormal,Q.hermitian]

theorem split_angular_diagonal (hd : d.IsValid) (i : I) :
    ((Q.splitBasis : M)⁻¹ * angularMatrix d * (Q.splitBasis : M)) i i =
      (d.leviContent (Q.order i).1 : ℂ) := by
  rw [Q.split_angular_matrix,Matrix.add_apply,diagonal_apply_eq,diagonal_mul]
  by_cases h : (d.block (Q.order i).1).topSize = (d.block (Q.order i).1).bottomSize
  · have he : d.splitGram Q.order i i = 0 := by
      unfold UnitaryBlockDatum.splitGram
      rw [if_neg]
      omega
    rw [he,mul_zero,add_zero]
  rw [d.offset_zero_of_unbalanced hd _ h,Complex.ofReal_zero,zero_mul,add_zero]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
