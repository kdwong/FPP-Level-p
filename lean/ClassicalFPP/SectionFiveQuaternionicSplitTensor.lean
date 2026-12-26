import ClassicalFPP.SectionFiveQuaternionicNoncompactRationalEquiv
import ClassicalFPP.SectionFiveQuaternionicSplitElement

/-! The original split element in the fixed noncompact tensor coordinates. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "hε" => signaturePlaneSign_square (Fin (s + m)) (Fin s)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε

/-- The tensor representing the prescribed original real split direction.
The plus sign is fixed by the original mixed embedding and its symplectic forms. -/
def quaternionicResidualSplitTensor (d : Fin s → ℝ) :
    (Fin (s + m) ⊕ Fin (s + m) → ℂ) ⊗[ℂ] (Fin s ⊕ Fin s → ℂ) :=
  ∑ i, (d i : ℂ) •
    ((Pi.single (.inl (i.castAdd m)) 1 ⊗ₜ[ℂ] Pi.single (.inr i) 1) +
      (Pi.single (.inr (i.castAdd m)) 1 ⊗ₜ[ℂ] Pi.single (.inl i) 1))

/-- In the original noncompact tensor equivalence, this tensor is exactly
one tensored with the original real split element. -/
theorem quaternionicResidualSplitTensor_original (d : Fin s → ℝ) :
    (originalQuaternionicNoncompactTensorEquiv (s + m) s
      (quaternionicResidualSplitTensor s m d)).val =
      (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d := by
  let B := quaternionicResidualSplitBlock s m d
  have hrect : (∑ i : Fin s, (d i : ℂ) •
      (Matrix.vecMulVec (Pi.single (.inl (i.castAdd m)) 1)
        (Pi.single (.inr i) 1) +
       Matrix.vecMulVec (Pi.single (.inr (i.castAdd m)) 1)
        (Pi.single (.inl i) 1))) = Matrix.fromBlocks 0 B B 0 := by
    ext (i | i) (j | j) <;>
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.vecMulVec_apply] <;>
      simp [Matrix.fromBlocks, Pi.single_apply,
        B, quaternionicResidualSplitBlock, eq_comm] <;>
        (first | rfl | (split_ifs <;> simp_all))
  have hTensor : (quaternionicNoncompactTensorEquiv
      (quaternionicResidualSplitTensor s m d)).val =
      quaternionicMixedEmbedding (Matrix.fromBlocks 0 B B 0) := by
    simp only [quaternionicResidualSplitTensor, map_sum, map_smul, map_add,
      Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_add,
      quaternionicNoncompactTensorEquiv_tmul]
    rw [← hrect]
    simp only [map_sum, map_smul, map_add]
  let e := quaternionicSymplecticComplexification ε hε
  apply e.injective
  apply Subtype.ext
  change ((quaternionicSymplecticComplexification ε hε)
      ((originalQuaternionicNoncompactTensorEquiv (s + m) s
        (quaternionicResidualSplitTensor s m d)).val)).val =
    ((quaternionicSymplecticComplexification ε hε)
      ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d)).val
  rw [originalQuaternionicNoncompactTensorEquiv_matrix]
  rw [hTensor]
  have hr : (e ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d)).val =
      (quaternionicResidualSplitElement s m d).val.val := by
    change (quaternionicSymplecticComplexificationMap ε
      ((1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d)).val = _
    rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
  rw [hr]
  apply (quaternionicCompactBlockCoordinates (Fin (s + m)) (Fin s)).injective
  simp only [quaternionicMixedEmbedding, AlgEquiv.apply_symm_apply]
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
    simp [B, quaternionicResidualSplitElement, quaternionicCrossSplitElement,
      SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
      quaternionicCompactBlockCoordinates, Matrix.J, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks, quaternionicResidualSplitBlock,
      Matrix.conjTranspose_apply, Matrix.one_apply, apply_ite,
      Complex.conj_ofReal, eq_comm] <;> split_ifs <;> simp_all

end ClassicalFPP.SectionFive
