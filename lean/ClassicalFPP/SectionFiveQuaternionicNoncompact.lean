import ClassicalFPP.SectionFiveQuaternionicCompactBlocks
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! The full noncompact symplectic space in compact signature blocks. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix LieAlgebra ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
local notation "Idx" => (I ⊕ J) ⊕ (I ⊕ J)
local notation "spIJ" => LieAlgebra.Symplectic.sp (I ⊕ J) ℂ
local notation "Rect" => Matrix (I ⊕ I) (J ⊕ J) ℂ
local notation "E" => quaternionicCompactBlockCoordinates I J
local notation "H" => (doubledRealForm (Matrix.diagonal (signaturePlaneSign I J))).map (algebraMap ℝ ℂ)

def quaternionicMixedEmbedding : Rect →ₗ[ℂ] spIJ where
  toFun X := ⟨(E).symm (Matrix.fromBlocks 0 (X * Matrix.J J ℂ)
    (X.transpose * Matrix.J I ℂ) 0), by
      rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
        mem_skewAdjointMatricesSubmodule]
      change ((E).symm _).transpose * Matrix.J (I ⊕ J) ℂ =
        Matrix.J (I ⊕ J) ℂ * (-((E).symm _))
      apply (E).injective
      have ht (Y : Matrix Idx Idx ℂ) : E Y.transpose = (E Y).transpose := rfl
      simp [map_mul, map_neg, ht, quaternionicCompactBlockCoordinates_J,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_neg, Matrix.transpose_mul, Matrix.mul_assoc]⟩
  map_add' X Y := Subtype.ext (by
    simp [Matrix.add_mul, Matrix.transpose_add, Matrix.fromBlocks_add, ← map_add])
  map_smul' c X := Subtype.ext (by
    simp [Matrix.smul_mul, Matrix.transpose_smul, Matrix.fromBlocks_smul, ← map_smul])

theorem quaternionicMixedEmbedding_injective : Function.Injective (quaternionicMixedEmbedding (I := I) (J := J)) := by
  intro X Y h
  have hm := congrArg (fun Z : spIJ ↦ E Z.val) h
  change E ((E).symm _) = E ((E).symm _) at hm
  simp only [AlgEquiv.apply_symm_apply] at hm
  have hb := congrArg (fun Z ↦ Z.toBlocks₁₂ * Matrix.J J ℂ) hm
  simpa [Matrix.mul_assoc, Matrix.J_squared] using hb

theorem quaternionicMixedEmbedding_range (Z : spIJ) :
    Z ∈ LinearMap.range quaternionicMixedEmbedding ↔ H * Z.val * H = -Z.val := by
  constructor
  · rintro ⟨X, rfl⟩
    apply (E).injective
    change E (H * ((E).symm _) * H) = E (-((E).symm _))
    simp only [map_mul, map_neg, quaternionicCompactBlockCoordinates_signature,
      AlgEquiv.apply_symm_apply]
    simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
  · intro h
    let Y := E Z.val
    have hs : Y.transpose * Matrix.fromBlocks (Matrix.J I ℂ) 0 0 (Matrix.J J ℂ) =
        Matrix.fromBlocks (Matrix.J I ℂ) 0 0 (Matrix.J J ℂ) * (-Y) := by
      have hz := Z.property
      change Z.val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J (I ⊕ J) ℂ) at hz
      rw [mem_skewAdjointMatricesLieSubalgebra,
        mem_skewAdjointMatricesSubmodule] at hz
      change Z.val.transpose * Matrix.J (I ⊕ J) ℂ = Matrix.J (I ⊕ J) ℂ * (-Z.val) at hz
      have ht (M : Matrix Idx Idx ℂ) : E M.transpose = (E M).transpose := rfl
      simpa only [map_mul, map_neg, ht, quaternionicCompactBlockCoordinates_J] using congrArg E hz
    have h21 : Y.toBlocks₁₂.transpose * Matrix.J I ℂ = Matrix.J J ℂ * (-Y.toBlocks₂₁) := by
      rw [← Matrix.fromBlocks_toBlocks Y] at hs
      have hb := congrArg Matrix.toBlocks₂₁ hs
      simpa [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_neg] using hb
    have hc : Matrix.J J ℂ * Y.toBlocks₁₂.transpose * Matrix.J I ℂ = Y.toBlocks₂₁ := by
      simpa [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.J J ℂ) (Matrix.J J ℂ),
        Matrix.J_squared] using congrArg (fun M ↦ Matrix.J J ℂ * M) h21
    have hf := congrArg E h
    change E (H * Z.val * H) = E (-Z.val) at hf
    simp only [map_mul, map_neg, quaternionicCompactBlockCoordinates_signature] at hf
    change Matrix.fromBlocks 1 0 0 (-1) * Y * Matrix.fromBlocks 1 0 0 (-1) = -Y at hf
    rw [← Matrix.fromBlocks_toBlocks Y] at hf
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_neg,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_inj] at hf
    have h11 : Y.toBlocks₁₁ = 0 := by
      ext i j
      exact CharZero.eq_neg_self_iff.mp (congrFun (congrFun hf.1 i) j)
    have h22 : Y.toBlocks₂₂ = 0 := by
      ext i j
      exact CharZero.eq_neg_self_iff.mp (congrFun (congrFun hf.2.2.2 i) j)
    refine ⟨-Y.toBlocks₁₂ * Matrix.J J ℂ, Subtype.ext ?_⟩
    change (E).symm _ = Z.val
    apply (E).injective
    rw [AlgEquiv.apply_symm_apply]
    change Matrix.fromBlocks 0 _ _ 0 = Y
    simp only [Matrix.mul_assoc, Matrix.J_squared, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_one, neg_neg, Matrix.transpose_mul, Matrix.transpose_neg, Matrix.J_transpose]
    rw [← Matrix.mul_assoc, hc, ← h11, ← h22, Matrix.fromBlocks_toBlocks]

def quaternionicNoncompactSpace : Submodule ℂ spIJ := LinearMap.range quaternionicMixedEmbedding

def quaternionicNoncompactTensorEquiv :
    ((I ⊕ I → ℂ) ⊗[ℂ] (J ⊕ J → ℂ)) ≃ₗ[ℂ] quaternionicNoncompactSpace (I := I) (J := J) :=
  ((TensorProduct.piScalarRight ℂ ℂ (I ⊕ I → ℂ) (J ⊕ J)).trans
    (Matrix.transposeLinearEquiv (J ⊕ J) (I ⊕ I) ℂ ℂ)).trans
      (LinearEquiv.ofInjective quaternionicMixedEmbedding quaternionicMixedEmbedding_injective)

theorem quaternionicNoncompactTensorEquiv_tmul (v : I ⊕ I → ℂ) (w : J ⊕ J → ℂ) :
    (quaternionicNoncompactTensorEquiv (v ⊗ₜ[ℂ] w)).val =
      quaternionicMixedEmbedding (Matrix.vecMulVec v w) := by
  apply congrArg quaternionicMixedEmbedding
  ext i j
  change w j • v i = v i * w j
  exact mul_comm _ _

end ClassicalFPP.SectionFive
