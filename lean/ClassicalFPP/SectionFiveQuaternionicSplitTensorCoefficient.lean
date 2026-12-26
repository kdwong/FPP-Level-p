import ClassicalFPP.SectionFiveQuaternionicSplitTensor
import ClassicalFPP.SectionFiveQuaternionicMovingTraceComparison

/-! The actual moving differential in the prescribed noncompact tensor coordinates. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "hε" => signaturePlaneSign_square (Fin (s + m)) (Fin s)
local notation "E" => quaternionicCompactBlockCoordinates (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε

/-- The prescribed real split matrix in the two compact defining blocks. -/
theorem quaternionicResidualSplitElement_compact_blocks (d : Fin s → ℝ) :
    (E) (quaternionicResidualSplitElement s m d).val.val =
      Matrix.fromBlocks 0
        (Matrix.fromBlocks (quaternionicResidualSplitBlock s m d) 0 0
          (-quaternionicResidualSplitBlock s m d))
        (Matrix.fromBlocks (quaternionicResidualSplitBlock s m d).transpose 0 0
          (-(quaternionicResidualSplitBlock s m d).transpose)) 0 := by
  ext ((i | i) | (j | j)) ((k | k) | (l | l)) <;>
    simp [quaternionicCompactBlockCoordinates, quaternionicResidualSplitElement,
      quaternionicCrossSplitElement, SectionFour.symplecticLevi,
      SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
      quaternionicResidualSplitBlock, Matrix.conjTranspose_apply, apply_ite,
      Complex.conj_ofReal] <;> split_ifs <;> simp_all

/-- The original split differential is the ordinary coordinate contraction
with the same split tensor. This uses the defining trace, so no normalization
of the Killing form is required. -/
theorem quaternionicSplitTraceDirection_tensor_tmul (d : Fin s → ℝ)
    (a : Fin (s + m) ⊕ Fin (s + m) → ℂ) (b : Fin s ⊕ Fin s → ℂ) :
    quaternionicSplitTraceDirection s m d
      (originalQuaternionicNoncompactTensorEquiv (s + m) s (a ⊗ₜ[ℂ] b)).val =
      ∑ i, (d i : ℂ) *
        (a (.inl (i.castAdd m)) * b (.inr i) +
          a (.inr (i.castAdd m)) * b (.inl i)) := by
  rw [quaternionicSplitTraceDirection_apply,
    originalQuaternionicNoncompactTensorEquiv_matrix,
    quaternionicNoncompactTensorEquiv_tmul]
  have ht := Matrix.trace_map (E)
    ((quaternionicResidualSplitElement s m d).val.val *
      (quaternionicMixedEmbedding (Matrix.vecMulVec a b)).val)
  rw [map_mul, quaternionicResidualSplitElement_compact_blocks] at ht
  change Matrix.trace (Matrix.fromBlocks 0 _ _ 0 * (E) ((E).symm _)) = _ at ht
  rw [AlgEquiv.apply_symm_apply, Matrix.fromBlocks_multiply] at ht
  rw [← ht]
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.J,
    Matrix.fromBlocks, Fintype.sum_sum_type, Matrix.one_apply,
    Matrix.vecMulVec_apply, quaternionicResidualSplitBlock,
    Matrix.transpose_apply, Finset.sum_add_distrib,
    mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  have hsum (f : Fin (s + m) → Fin s → ℂ) :
      (∑ i, ∑ j, f i j) = ∑ j, ∑ i, f i j := Finset.sum_comm
  rw [hsum, hsum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end ClassicalFPP.SectionFive
