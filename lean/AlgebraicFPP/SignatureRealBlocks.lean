import ClassicalFPP.SectionSixSignatureMatrices
import ClassicalFPP.CartanEigenspaces
import ClassicalFPP.SectionSixNilradical

/-! The symmetric off-diagonal block in the original real basis. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2400
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E I F K : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  (P : CartanPair A (SignatureRealLieAlgebra E I F K))
  (hθ : P.theta = signatureRealCartan E I F K)

local notation "L₁" => CompactRowIndex E I
local notation "L₂" => CompactRowIndex F K
local notation "g₀" => SignatureRealLieAlgebra E I F K
local notation "Φ" => signatureComplexificationEquiv E I F K


def signatureRectangle : P.p →ₗ[ℂ] Matrix L₁ L₂ ℂ where
  toFun X := ((Φ) X.val).val.toBlocks₁₂
  map_add' X Y := by
    change ((Φ) (X.val + Y.val)).val.toBlocks₁₂ = _
    rw [map_add]
    rfl
  map_smul' z X := by
    change ((Φ) (z • X.val)).val.toBlocks₁₂ = _
    rw [map_smul]
    rfl

include hθ in
theorem signatureRectangle_matrix (X : P.p) :
    ((Φ) X.val).val = fromBlocks 0 (signatureRectangle P X)
      (signatureRectangle P X).transpose 0 := by
  have h := (cartan_noncompact_iff_complexTheta_neg (P := P) X.val).mp X.property
  have ht := congrArg (fun x ↦ ((Φ) x).val) h
  rw [hθ,signatureComplexificationEquiv_cartan,map_neg] at ht
  change (orthogonalSignatureCartan E I F K ((Φ) X.val)).val = -((Φ) X.val).val at ht
  have hu := ht
  rw [orthogonalSignatureCartan_val,orthogonalSignatureMatrix_conjugation,
    matrixTheta_eq_neg_iff] at ht
  rw [orthogonalSignatureCartan_eq_neg_transpose,neg_inj] at hu
  ext (i | i) (j | j)
  · exact ht _ _ rfl
  · rfl
  · exact (congrFun (congrFun hu (.inr i)) (.inl j)).symm
  · exact ht _ _ rfl

include hθ in
theorem signatureRectangle_bijective : Function.Bijective (signatureRectangle P) := by
  refine ⟨fun X Y h ↦ ?_,fun M ↦ ?_⟩
  · apply Subtype.ext
    apply (Φ).injective
    apply Subtype.ext
    change ((Φ) X.val).val = ((Φ) Y.val).val
    rw [signatureRectangle_matrix P hθ X,signatureRectangle_matrix P hθ Y,h]
  · let T := fromBlocks (0 : Matrix L₁ L₁ ℂ) M M.transpose (0 : Matrix L₂ L₂ ℂ)
    have hT : T.transpose = T := by simp [T,fromBlocks_transpose]
    have hm : T ∈ skewAdjointMatricesLieSubalgebra (orthogonalSignatureMatrix E I F K) := by
      rw [mem_skewAdjointMatricesLieSubalgebra,mem_skewAdjointMatricesSubmodule]
      change T.transpose * orthogonalSignatureMatrix E I F K =
        orthogonalSignatureMatrix E I F K * (-T)
      rw [hT]
      simp [T,orthogonalSignatureMatrix,fromBlocks_neg,fromBlocks_multiply]
    let X := (Φ).symm ⟨T,hm⟩
    have hx : ((Φ) X).val = T := congrArg Subtype.val ((Φ).apply_symm_apply ⟨T,hm⟩)
    have hp : X ∈ P.p := by
      rw [cartan_noncompact_iff_complexTheta_neg (P := P),hθ]
      apply (Φ).injective
      change (Φ) (complexificationLieEquiv (signatureRealCartan E I F K) X) = (Φ) (-X)
      rw [signatureComplexificationEquiv_cartan,map_neg]
      apply Subtype.ext
      rw [orthogonalSignatureCartan_eq_neg_transpose]
      change -((Φ) X).val.transpose = -((Φ) X).val
      rw [hx,hT]
    refine ⟨⟨X,hp⟩,?_⟩
    change ((Φ) X).val.toBlocks₁₂ = M
    rw [hx]
    rfl

def signatureRectangleEquiv : P.p ≃ₗ[ℂ] Matrix L₁ L₂ ℂ :=
  LinearEquiv.ofBijective (signatureRectangle P) (signatureRectangle_bijective P hθ)

theorem signatureRectangleEquiv_matrix (M : Matrix L₁ L₂ ℂ) :
    ((Φ) ((signatureRectangleEquiv P hθ).symm M).val).val =
      fromBlocks 0 M M.transpose 0 := by
  have h : signatureRectangle P ((signatureRectangleEquiv P hθ).symm M) = M :=
    (signatureRectangleEquiv P hθ).apply_symm_apply M
  rw [signatureRectangle_matrix P hθ,h]

end ClassicalFPP.SectionSix
