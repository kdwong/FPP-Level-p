import ClassicalFPP.SectionSixOriginalSplitLevi

/-! Positive unitary split directions inside the original orthogonal Levi. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable (E I F K : Type u) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

/-- The positive unitary factors, with zero on the residual orthogonal factor,
give an actual matrix in the original signature rotation centralizer. -/
def signatureUnitaryCentralizerElement (a : I → ℝ) (b : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
    (X : ∀ v : RotationPositiveLevel (Sum.elim a b),
      unitarySignatureLie (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) v)) :
    orthogonalMatrixCentralizer (realOrthogonalSignatureMatrix E I F K)
      (signatureRotationMatrix E I F K a b) := by
  letI : DecidableEq (RotationNormalIndex (E ⊕ F) (Sum.elim a b)) := instDecidableEqSum
  let e := signatureLevelIndexEquiv E I F K a b ha hb
  let N := orthogonalAllBlocksLieEquiv
    (rotationZeroForm (Sum.elim a b) (signatureZeroAxisForm E F) (signaturePlaneSign I K))
    (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K))
    (fun v : RotationPositiveLevel (Sum.elim a b) ↦ v.val) Subtype.val_injective
    (rotationPositiveLevel_pos (Sum.elim a b)) (0, X)
  let M := Matrix.reindexAlgEquiv ℝ ℝ e N.val
  refine ⟨M, ?_⟩
  apply (realMatrixReindex_centralizer_iff e.symm _ _ M).mp
  change M.submatrix e e ∈ orthogonalMatrixCentralizer
    ((realOrthogonalSignatureMatrix E I F K).submatrix e e)
    ((signatureRotationMatrix E I F K a b).submatrix e e)
  have hM : M.submatrix e e = N.val := by
    ext i j
    change N.val (e.symm (e i)) (e.symm (e j)) = N.val i j
    rw [e.symm_apply_apply, e.symm_apply_apply]
  rw [hM, signature_form_level_coordinates, signature_rotation_level_coordinates]
  exact N.property

theorem signatureUnitaryCentralizerElement_matrix (a : I → ℝ) (b : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
    (X : ∀ v : RotationPositiveLevel (Sum.elim a b),
      unitarySignatureLie (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) v)) :
    (signatureUnitaryCentralizerElement E I F K a b ha hb X).val =
      Matrix.reindexAlgEquiv ℝ ℝ (signatureLevelIndexEquiv E I F K a b ha hb)
        (Matrix.fromBlocks 0 0 0
          (complexMatrixRealification (Matrix.blockDiagonal' (fun v ↦ (X v).val)))) := rfl

theorem signatureUnitaryCentralizerElement_symmetric (a : I → ℝ) (b : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
    (X : ∀ v : RotationPositiveLevel (Sum.elim a b),
      unitarySignatureLie (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) v))
    (hX : ∀ v, star (X v).val = (X v).val) :
    (signatureUnitaryCentralizerElement E I F K a b ha hb X).val.transpose =
      (signatureUnitaryCentralizerElement E I F K a b ha hb X).val := by
  rw [signatureUnitaryCentralizerElement_matrix, realMatrixReindex_transpose]
  have hB : star (Matrix.blockDiagonal' (fun v ↦ (X v).val)) =
      Matrix.blockDiagonal' (fun v ↦ (X v).val) := by
    change (Matrix.blockDiagonal' (fun v ↦ (X v).val))ᴴ = _
    rw [Matrix.blockDiagonal'_conjTranspose]
    congr 1
    funext v
    exact hX v
  have hR := realification_selfAdjoint_transpose _ hB
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_zero,
    Matrix.transpose_zero, hR]

variable {A₀ B : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)]
  [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K)]
  {P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)} (Q : ProperThetaStableParabolic P B)

def signatureUnitaryOriginalLeviElement (a : I → ℝ) (b : K → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
    (X : ∀ v : RotationPositiveLevel (Sum.elim a b),
      unitarySignatureLie (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) v)) : Q.l :=
  signatureCentralizerOriginalLeviElement E I F K Q a b hgrading
    (signatureUnitaryCentralizerElement E I F K a b ha hb X)

/-- The nilradical half-sum is zero on the actual orthogonal images of
all self-adjoint directions in the positive unitary factors. -/
theorem signature_original_halfTrace_zero_on_unitary_split
    (hθ : P.theta = signatureRealCartan E I F K)
    (a : I → ℝ) (b : K → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
    (hgrading : (Q.grading : ℂ ⊗[ℝ] SignatureRealLieAlgebra E I F K) =
      Complex.I ⊗ₜ[ℝ] signatureRotation E I F K a b)
    (X : ∀ v : RotationPositiveLevel (Sum.elim a b),
      unitarySignatureLie (rotationLevelForm (Sum.elim a b) (signaturePlaneSign I K) v))
    (hX : ∀ v, star (X v).val = (X v).val) :
    Q.leviRhoUCharacter (signatureUnitaryOriginalLeviElement E I F K Q a b ha hb hgrading X) = 0 :=
  signature_original_halfTrace_zero_on_symmetric_centralizer E I F K Q hθ a b hgrading _
    (signatureUnitaryCentralizerElement_symmetric E I F K a b ha hb X hX)

end ClassicalFPP.SectionSix
