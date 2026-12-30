import AlgebraicFPP.Symplectic.ChamberEndBracket
import ClassicalFPP.SectionFiveExchangeOriginalCompact
import ClassicalFPP.SectionFiveQuaternionicOrdinaryCompact
import ClassicalFPP.SectionFiveQuaternionicOrdinaryParabolic

/-! The sum of the first end parabolic and the positive compact factor is the full end algebra. -/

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
private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

abbrev endPositiveCompactInclusion (m : ℕ) := (endCompactProductInclusion m).comp
  (LieHom.inl ℂ (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
    (LieAlgebra.Symplectic.sp (Fin 1) ℂ))

abbrev endLinePositive (m : ℕ) :=
  (symplecticCoordinateLieEquiv
    (finSumFinEquiv : Fin 1 ⊕ Fin m ≃ Fin (1 + m))).toLieHom.comp
      ((quaternionicCompactBlockLieHom (Fin 1) (Fin m)).comp
        (LieHom.inl ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ)
          (LieAlgebra.Symplectic.sp (Fin m) ℂ)))
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem hEndCompactSplitCoordinates
    (X Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
    quaternionicOrdinarySplitMatrixCoordinates 1 m ℂ
      ((quaternionicSymplecticComplexification
        (signaturePlaneSign (Fin (1 + m)) (Fin 1))
        (signaturePlaneSign_square _ _))
          ((endCompactProductInclusion m) ((endLinePositive m) X, Y))).val =
      Matrix.fromBlocks (Matrix.fromBlocks X.val 0 0
        (0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)) 0 0 Y.val := by
  let C := quaternionicSymplecticComplexification
    (signaturePlaneSign (Fin (1 + m)) (Fin 1)) (signaturePlaneSign_square _ _)
  change quaternionicOrdinarySplitMatrixCoordinates 1 m ℂ
    (C (C.symm (quaternionicCompactBlockLieHom (Fin (1 + m)) (Fin 1)
      ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1)
        ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm
          ((endLinePositive m) X, Y)))))).val = _
  rw [C.apply_symm_apply, LieEquiv.apply_symm_apply]
  have hline : ((endLinePositive m) X).val = symplecticCoordinateReindex
      (finSumFinEquiv : Fin 1 ⊕ Fin m ≃ Fin (1 + m))
        ((quaternionicCompactBlockCoordinates (Fin 1) (Fin m)).symm
          (Matrix.fromBlocks X.val 0 0
            (0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ))) := rfl
  change quaternionicOrdinarySplitMatrixCoordinates 1 m ℂ
    ((quaternionicCompactBlockCoordinates (Fin (1 + m)) (Fin 1)).symm
      (Matrix.fromBlocks ((endLinePositive m) X).val 0 0 Y.val)) = _
  rw [hline]
  ext (((i | i) | (z | z)) | (i | i)) (((j | j) | (w | w)) | (j | j)) <;>
    simp [quaternionicOrdinarySplitMatrixCoordinates, quaternionicOrdinarySplitIndices,
      quaternionicCompactBlockCoordinates, symplecticCoordinateReindex,
      Matrix.reindexAlgEquiv, Matrix.reindex_apply, Matrix.symm_reindexAlgEquiv,
      Matrix.fromBlocks]
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem hEndPairedCompactParabolic (X : LieAlgebra.Symplectic.sp (Fin 1) ℂ) :
    (endCompactProductInclusion m) ((endLinePositive m) X, exchangeSignLieEquiv (Fin 1) X) ∈
      quaternionicResidualOrdinaryParabolic 1 m (quaternionicResidualRegularParameters 1) := by
  let C := quaternionicSymplecticComplexification
    (signaturePlaneSign (Fin (1 + m)) (Fin 1)) (signaturePlaneSign_square _ _)
  let H := (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement 1 m
    (quaternionicResidualRegularParameters 1)
  have hH : (C H).val = (quaternionicResidualSplitElement 1 m
      (quaternionicResidualRegularParameters 1)).val.val := by
    change (quaternionicSymplecticComplexificationMap _ H).val = _
    rw [quaternionicSymplecticComplexificationMap_tmul, one_smul]
  have hW : symplecticLineWeightMatrix
      (fun i : Fin 1 ↦ ((quaternionicResidualRegularParameters 1 i : ℝ) : ℂ)) = 1 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      norm_num [symplecticLineWeightMatrix, quaternionicResidualRegularParameters, Matrix.diagonal_apply, Matrix.one_apply]
  have hc := pairedCompactBlock_commutes_split X.val
    (0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)
    (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)
    (symplecticSignMatrix (Fin 1) ℂ) (symplecticSignMatrix_square (Fin 1) ℂ)
    (Commute.one_right X.val)
  have hz : ⁅H, (endCompactProductInclusion m)
      ((endLinePositive m) X, exchangeSignLieEquiv (Fin 1) X)⁆ = 0 := by
    apply C.injective
    rw [C.toLieHom.map_lie, map_zero]
    apply Subtype.ext
    apply (quaternionicOrdinarySplitMatrixCoordinates 1 m ℂ).injective
    change quaternionicOrdinarySplitMatrixCoordinates 1 m ℂ
      ((C H).val * (C ((endCompactProductInclusion m)
        ((endLinePositive m) X, exchangeSignLieEquiv (Fin 1) X))).val -
        (C ((endCompactProductInclusion m)
          ((endLinePositive m) X, exchangeSignLieEquiv (Fin 1) X))).val * (C H).val) = 0
    rw [map_sub, map_mul, map_mul, hH,
      quaternionicResidualSplitElement_paired_blocks, hW, hEndCompactSplitCoordinates,
      exchangeSignLieEquiv_val]
    exact sub_eq_zero.mpr hc.eq.symm
  apply Submodule.mem_iSup_of_mem (⟨0, le_rfl⟩ : {r : ℝ // 0 ≤ r})
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅H, (endCompactProductInclusion m)
    ((endLinePositive m) X, exchangeSignLieEquiv (Fin 1) X)⁆ = ((0 : ℝ) : ℂ) • _
  rw [hz, Complex.ofReal_zero, zero_smul]
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem hEndPositiveCompactSpan :
    (quaternionicResidualOrdinaryParabolic 1 m
      (quaternionicResidualRegularParameters 1)).toSubmodule ⊔
        (endPositiveCompactInclusion m).range.toSubmodule = ⊤ := by
  let P₁ := originalQuaternionicSymplecticCartanPair (1 + m) 1
  apply top_unique
  rw [← quaternionicResidualOrdinaryParabolic_compact_sum 1 m
    (quaternionicResidualRegularParameters 1)]
  refine sup_le le_sup_left ?_
  intro z hz
  change z ∈ P₁.k at hz
  rw [← show P₁.inclusion.range = P₁.k from P₁.range_eq_fixed] at hz
  obtain ⟨D, rfl⟩ := hz
  let XY := quaternionicCompactProductDefiningLieEquiv (1 + m) 1 D
  let X := (exchangeSignLieEquiv (Fin 1)).symm XY.2
  have hD : P₁.inclusion D = (endCompactProductInclusion m) (XY.1, XY.2) := by
    change quaternionicCompactOriginalTangentInclusion (1 + m) 1 D =
      quaternionicCompactOriginalTangentInclusion (1 + m) 1
        ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1).symm
          ((quaternionicCompactProductDefiningLieEquiv (1 + m) 1) D))
    rw [LieEquiv.symm_apply_apply]
  have he : (endCompactProductInclusion m) (XY.1, XY.2) =
      (endCompactProductInclusion m) ((endLinePositive m) X, exchangeSignLieEquiv (Fin 1) X) +
        (endPositiveCompactInclusion m) (XY.1 - (endLinePositive m) X) := by
    have hp : (XY.1, XY.2) =
        ((endLinePositive m) X, exchangeSignLieEquiv (Fin 1) X) +
          (XY.1 - (endLinePositive m) X, (0 : LieAlgebra.Symplectic.sp (Fin 1) ℂ)) := by
      rw [Prod.mk_add_mk, add_zero, add_comm ((endLinePositive m) X), sub_add_cancel]
      exact congrArg (fun Y ↦ (XY.1, Y)) ((exchangeSignLieEquiv (Fin 1)).apply_symm_apply XY.2).symm
    exact (congrArg (endCompactProductInclusion m) hp).trans (map_add (endCompactProductInclusion m) _ _)
  exact Submodule.mem_sup.mpr
    ⟨_, hEndPairedCompactParabolic (m := m) X, _, ⟨XY.1 - (endLinePositive m) X, rfl⟩,
      (hD.trans he).symm⟩

end ClassicalFPP.SectionFive.Chamber
