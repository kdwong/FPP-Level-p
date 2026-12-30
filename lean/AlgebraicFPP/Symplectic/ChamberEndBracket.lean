import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveQuaternionicOriginalNoncompact
import ClassicalFPP.SectionFiveQuaternionicSplitElement
import ClassicalFPP.SectionFiveMinusculeCoroots
import ClassicalFPP.SectionFourSymplecticRadical

/-! The compact action and the split axis on the end rank-one factor. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : ℕ}

abbrev endCompactProductInclusion (m : ℕ) :=
  (quaternionicCompactOriginalTangentInclusion (1 + m) 1).comp
    (quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm.toLieHom

abbrev endNoncompactTensor (m : ℕ) :
    ((Fin (1 + m) ⊕ Fin (1 + m) → ℂ) ⊗[ℂ] (Fin 1 ⊕ Fin 1 → ℂ)) →ₗ[ℂ]
      (ℂ ⊗[ℝ] quaternionicSymplecticRealLie
        (signaturePlaneSign (Fin (1 + m)) (Fin 1))) :=
  (quaternionicSymplecticComplexification
    (signaturePlaneSign (Fin (1 + m)) (Fin 1)) (signaturePlaneSign_square _ _)).symm.toLinearMap.comp
    ((quaternionicNoncompactSpace (I := Fin (1 + m)) (J := Fin 1)).subtype.comp
      (quaternionicNoncompactTensorEquiv (I := Fin (1 + m)) (J := Fin 1)).toLinearMap)

abbrev endNoncompactSlice (m : ℕ) (w : Fin 1 ⊕ Fin 1 → ℂ) :=
  (endNoncompactTensor m).comp
    ((TensorProduct.mk ℂ (Fin (1 + m) ⊕ Fin (1 + m) → ℂ)
      (Fin 1 ⊕ Fin 1 → ℂ)).flip w)

theorem hEndNoncompactBracket
    (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
    (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ)
    (v : Fin (1 + m) ⊕ Fin (1 + m) → ℂ) (w : Fin 1 ⊕ Fin 1 → ℂ) :
    ⁅(endCompactProductInclusion m) (X, Y), (endNoncompactSlice m) w v⁆ =
      (endNoncompactSlice m) w (minusculeDefiningLieHom X v) +
        (endNoncompactSlice m) (minusculeDefiningLieHom Y w) v := by
  let Z := (quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, Y)
  have h := originalQuaternionic_noncompact_tensor_lie (1 + m) 1 Z v w
  dsimp only [Z] at h
  simp only [LieEquiv.apply_symm_apply] at h
  change ⁅(endCompactProductInclusion m) (X, Y), (endNoncompactTensor m) (v ⊗ₜ[ℂ] w)⁆ =
    (endNoncompactTensor m) (X.val.mulVec v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y.val.mulVec w) at h
  rw [map_add] at h
  exact h

theorem hEndNoncompactPositiveBracket
    (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
    (v : Fin (1 + m) ⊕ Fin (1 + m) → ℂ) (w : Fin 1 ⊕ Fin 1 → ℂ) :
    ⁅(endCompactProductInclusion m) (X, 0), (endNoncompactSlice m) w v⁆ =
      (endNoncompactSlice m) w (minusculeDefiningLieHom X v) := by
  have h := hEndNoncompactBracket X 0 v w
  change ⁅(endCompactProductInclusion m) (X, 0), (endNoncompactSlice m) w v⁆ =
    (endNoncompactSlice m) w (minusculeDefiningLieHom X v) +
      (endNoncompactTensor m) (v ⊗ₜ[ℂ] minusculeDefiningLieHom 0 w) at h
  simpa only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero] using h

abbrev endPositiveIndex (m : ℕ) := Fin (1 + m) ⊕ Fin (1 + m)

abbrev endPositiveDefining (m : ℕ) := (endPositiveIndex m) → ℂ

abbrev endPositiveE (m : ℕ) (k : Fin (1 + m)) : (endPositiveDefining m) := Pi.single (.inl k) 1

abbrev endPositiveF (m : ℕ) (k : Fin (1 + m)) : (endPositiveDefining m) := Pi.single (.inr k) 1

abbrev endNegativeE : Fin 1 ⊕ Fin 1 → ℂ := Pi.single (.inl 0) 1

abbrev endNegativeF : Fin 1 ⊕ Fin 1 → ℂ := Pi.single (.inr 0) 1

abbrev endSplit (m : ℕ) := (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 1 m ![1]

abbrev endComplexification (m : ℕ) := quaternionicSymplecticComplexification
  (signaturePlaneSign (Fin (1 + m)) (Fin 1)) (signaturePlaneSign_square _ _)

abbrev endBlockCoordinates (m : ℕ) := quaternionicCompactBlockCoordinates (Fin (1 + m)) (Fin 1)

abbrev endBlockMatrix (m : ℕ) := (endBlockCoordinates m).toLinearMap.comp
  ((LieAlgebra.Symplectic.sp (Fin (1 + m) ⊕ Fin 1) ℂ).incl.toLinearMap.comp
    (endComplexification m).toLinearMap)

theorem hEndBlockMatrix_injective : Function.Injective (endBlockMatrix m) :=
  (endBlockCoordinates m).injective.comp (Subtype.val_injective.comp (endComplexification m).injective)

theorem hEndBlockMatrix_lie (X Y : ℂ ⊗[ℝ] quaternionicSymplecticRealLie
    (signaturePlaneSign (Fin (1 + m)) (Fin 1))) :
    (endBlockMatrix m) ⁅X, Y⁆ = (endBlockMatrix m) X * (endBlockMatrix m) Y - (endBlockMatrix m) Y * (endBlockMatrix m) X := by
  change (endBlockCoordinates m) ((endComplexification m) ⁅X, Y⁆).val = _
  rw [(endComplexification m).map_lie]
  change (endBlockCoordinates m) (((endComplexification m) X).val * ((endComplexification m) Y).val -
    ((endComplexification m) Y).val * ((endComplexification m) X).val) = _
  rw [map_sub, map_mul, map_mul] <;> rfl

theorem hEndBlockMatrix_compact (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
    (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
    (endBlockMatrix m) ((endCompactProductInclusion m) (X, Y)) = Matrix.fromBlocks X.val 0 0 Y.val := by
  let D := (quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm (X, Y)
  have h := quaternionicCompactOriginalTangentInclusion_matrix (1 + m) 1 D
  change (endBlockCoordinates m) ((endComplexification m)
      (quaternionicCompactOriginalTangentInclusion (1 + m) 1 D)).val = _
  rw [h, (endBlockCoordinates m).apply_symm_apply]
  dsimp only [D]
  rw [LieEquiv.apply_symm_apply]

theorem hEndSliceBlockMatrix_basis (i : (endPositiveIndex m)) (j : Fin 1 ⊕ Fin 1) :
    (endBlockMatrix m) ((endNoncompactSlice m) (Pi.single j 1) (Pi.single i 1)) =
      Matrix.fromBlocks 0 (Matrix.single i j (1 : ℂ) * Matrix.J (Fin 1) ℂ)
        (Matrix.single j i (1 : ℂ) * Matrix.J (Fin (1 + m)) ℂ) 0 := by
  let T := quaternionicNoncompactTensorEquiv (I := Fin (1 + m)) (J := Fin 1)
  change (endBlockCoordinates m)
    ((endComplexification m) ((endComplexification m).symm (T (Pi.single i 1 ⊗ₜ[ℂ] Pi.single j 1)).val)).val = _
  rw [(endComplexification m).apply_symm_apply, quaternionicNoncompactTensorEquiv_tmul]
  have hsingle : Matrix.vecMulVec (Pi.single i (1 : ℂ)) (Pi.single j 1) = Matrix.single i j 1 := by
    exact (Matrix.single_eq_single_vecMulVec_single i j).symm
  rw [hsingle]
  change (endBlockCoordinates m) ((endBlockCoordinates m).symm (Matrix.fromBlocks 0
    (Matrix.single i j (1 : ℂ) * Matrix.J (Fin 1) ℂ)
    ((Matrix.single i j (1 : ℂ)).transpose * Matrix.J (Fin (1 + m)) ℂ) 0)) = _
  rw [(endBlockCoordinates m).apply_symm_apply, Matrix.transpose_single]

theorem hEndSingleMulJ {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype J]
    (a : I) (b : J) :
    Matrix.single a (Sum.inl b : J ⊕ J) (1 : ℂ) * Matrix.J J ℂ = -Matrix.single a (Sum.inr b : J ⊕ J) 1 ∧
      Matrix.single a (Sum.inr b : J ⊕ J) (1 : ℂ) * Matrix.J J ℂ = Matrix.single a (Sum.inl b : J ⊕ J) 1 := by
  constructor <;> ext i (j | j) <;> by_cases hi : i = a
  all_goals first
    | subst i; simp [Matrix.single_mul_apply_same, Matrix.J, Matrix.one_apply, Matrix.single_apply, eq_comm]
    | simp [Matrix.single_mul_apply_of_ne _ _ _ _ _ hi, Matrix.single_apply, hi, Ne.symm hi]

theorem hEndSliceEE (k : Fin (1 + m)) :
    (endBlockMatrix m) ((endNoncompactSlice m) endNegativeE ((endPositiveE m) k)) =
      Matrix.fromBlocks 0 (-Matrix.single (.inl k) (.inr 0) (1 : ℂ))
        (-Matrix.single (.inl 0) (.inr k) (1 : ℂ)) 0 := by
  rw [show endNegativeE = Pi.single (.inl 0) 1 from rfl,
    show (endPositiveE m) k = Pi.single (.inl k) 1 from rfl, hEndSliceBlockMatrix_basis,
    (hEndSingleMulJ (I := (endPositiveIndex m)) (.inl k) (0 : Fin 1)).1, (hEndSingleMulJ (I := Fin 1 ⊕ Fin 1) (.inl (0 : Fin 1)) k).1]

theorem hEndSliceFE (k : Fin (1 + m)) :
    (endBlockMatrix m) ((endNoncompactSlice m) endNegativeE ((endPositiveF m) k)) =
      Matrix.fromBlocks 0 (-Matrix.single (.inr k) (.inr 0) (1 : ℂ))
        (Matrix.single (.inl 0) (.inl k) (1 : ℂ)) 0 := by
  rw [show endNegativeE = Pi.single (.inl 0) 1 from rfl,
    show (endPositiveF m) k = Pi.single (.inr k) 1 from rfl, hEndSliceBlockMatrix_basis,
    (hEndSingleMulJ (I := (endPositiveIndex m)) (.inr k) (0 : Fin 1)).1, (hEndSingleMulJ (I := Fin 1 ⊕ Fin 1) (.inl (0 : Fin 1)) k).2]

theorem hEndSliceEF (k : Fin (1 + m)) :
    (endBlockMatrix m) ((endNoncompactSlice m) endNegativeF ((endPositiveE m) k)) =
      Matrix.fromBlocks 0 (Matrix.single (.inl k) (.inl 0) (1 : ℂ))
        (-Matrix.single (.inr 0) (.inr k) (1 : ℂ)) 0 := by
  rw [show endNegativeF = Pi.single (.inr 0) 1 from rfl,
    show (endPositiveE m) k = Pi.single (.inl k) 1 from rfl, hEndSliceBlockMatrix_basis,
    (hEndSingleMulJ (I := (endPositiveIndex m)) (.inl k) (0 : Fin 1)).2, (hEndSingleMulJ (I := Fin 1 ⊕ Fin 1) (.inr (0 : Fin 1)) k).1]

theorem hEndSplitBasis : (endSplit m) =
    (endNoncompactSlice m) endNegativeF ((endPositiveE m) 0) +
      (endNoncompactSlice m) endNegativeE ((endPositiveF m) 0) := by
  apply hEndBlockMatrix_injective
  rw [map_add, hEndSliceEF, hEndSliceFE, Matrix.fromBlocks_add]
  have hsplit : ((endComplexification m) (endSplit m)).val =
      (quaternionicResidualSplitElement 1 m ![1]).val.val := by
    change (quaternionicSymplecticComplexificationMap _ ((1 : ℂ) ⊗ₜ[ℝ]
      quaternionicResidualSplitElement 1 m ![1])).val = _
    rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
  change (endBlockCoordinates m) ((endComplexification m) (endSplit m)).val = _
  rw [hsplit]
  ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
    simp [endBlockCoordinates, quaternionicCompactBlockCoordinates,
      quaternionicResidualSplitElement, quaternionicCrossSplitElement_matrix,
      quaternionicResidualSplitBlock, SectionFour.symplecticLeviMatrix,
      Matrix.reindexAlgEquiv, Matrix.reindex_apply, Matrix.fromBlocks, Matrix.single_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply, Fin.eq_zero, show Fin.castAdd m (0 : Fin 1) = 0 from Fin.ext rfl, eq_comm]

abbrev endUpperBracket (m : ℕ) (k : Fin (1 + m)) := -SectionFour.symplecticUpper (SectionFour.symmetricRoot 0 k)

abbrev endDiagonalBracket (m : ℕ) (k : Fin (1 + m)) := minusculeDifferenceRoot 0 k

abbrev endNegativeH := (minusculeDiagonal (Pi.single (0 : Fin 1) (1 : ℂ))).val

end ClassicalFPP.SectionFive.Chamber
