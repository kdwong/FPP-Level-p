import ClassicalFPP.SectionFourSymplecticZeroRotation

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {Z I : Type*} [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]

local notation "N" => Matrix ((Z ⊕ Z) ⊕ (I ⊕ I)) ((Z ⊕ Z) ⊕ (I ⊕ I)) ℝ

def zeroSymplecticFormCentralizerReindex (a : I → ℝ) :
    orthogonalMatrixCentralizerGroup (Matrix.J (Z ⊕ I) ℝ)
      (symplecticZeroExtendedRotation a) ≃*
    orthogonalMatrixCentralizerGroup (Matrix.fromBlocks (Matrix.J Z ℝ) 0 0 (Matrix.J I ℝ))
      (zeroRotationExtension (weightedRotation a)) :=
  (formCentralizerReindexEquiv (zeroSymplecticShuffle Z I) (Matrix.J (Z ⊕ I) ℝ)
      (symplecticZeroExtendedRotation a)).trans
    (MulEquiv.subgroupCongr (by
      change orthogonalMatrixCentralizerGroup
        (zeroSymplecticReindex (Matrix.J (Z ⊕ I) ℝ))
        (zeroSymplecticReindex (symplecticZeroExtendedRotation a)) = _
      rw [zeroSymplecticReindex_J, zeroSymplecticReindex_rotation]))

theorem zeroSymplecticFormCentralizerReindex_matrix (a : I → ℝ)
    (g : orthogonalMatrixCentralizerGroup (Matrix.J (Z ⊕ I) ℝ)
      (symplecticZeroExtendedRotation a)) :
    ((zeroSymplecticFormCentralizerReindex a g).val : N) =
      zeroSymplecticReindex (g.val : Matrix _ _ ℝ) := rfl

def zeroSymplecticFormLieCentralizerReindex (a : I → ℝ) :
    orthogonalMatrixCentralizer (Matrix.J (Z ⊕ I) ℝ)
      (symplecticZeroExtendedRotation a) ≃ₗ⁅ℝ⁆
    orthogonalMatrixCentralizer (Matrix.fromBlocks (Matrix.J Z ℝ) 0 0 (Matrix.J I ℝ))
      (zeroRotationExtension (weightedRotation a)) :=
  (formLieCentralizerReindexEquiv (zeroSymplecticShuffle Z I) (Matrix.J (Z ⊕ I) ℝ)
      (symplecticZeroExtendedRotation a)).trans
    (LieEquiv.ofEq _ _ (by
      change (orthogonalMatrixCentralizer
        (zeroSymplecticReindex (Matrix.J (Z ⊕ I) ℝ))
        (zeroSymplecticReindex (symplecticZeroExtendedRotation a)) : Set N) = _
      rw [zeroSymplecticReindex_J, zeroSymplecticReindex_rotation]))

theorem zeroSymplecticFormLieCentralizerReindex_matrix (a : I → ℝ)
    (X : orthogonalMatrixCentralizer (Matrix.J (Z ⊕ I) ℝ)
      (symplecticZeroExtendedRotation a)) :
    (zeroSymplecticFormLieCentralizerReindex a X).val = zeroSymplecticReindex X.val := rfl

/-- The zero eigenspace contributes its ORIGINAL symplectic group. The
other factor is the actual nonzero centralizer, with no assumed separation. -/
def zeroSymplecticCentralizerGroupEquiv (ε c : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (hc : ∀ i, 0 < c i) :
    (Matrix.symplecticGroup Z ℝ × signedWeightedSymplecticCentralizerGroup ε c) ≃*
      symplecticMatrixCentralizerGroup
        (symplecticZeroExtendedRotation (Z := Z) (fun i ↦ ε i * c i)) :=
  (MulEquiv.prodCongr symplecticFormUnitsEquiv
      (symplecticCentralizerUnitsEquiv (signedWeightedSymplecticRotation ε c))).trans
    ((zeroCentralizerGroupEquiv (Matrix.J Z ℝ) (Matrix.J I ℝ)
        (signedWeightedSymplecticRotation ε c) (signedSymplecticRotationInverse ε c)
        (signedSymplecticRotation_mul_inverse ε c hε hc)
        (signedSymplecticRotation_inverse_mul ε c hε hc)).trans
      ((zeroSymplecticFormCentralizerReindex (fun i ↦ ε i * c i)).symm.trans
        (symplecticCentralizerUnitsEquiv
          (symplecticZeroExtendedRotation (Z := Z) (fun i ↦ ε i * c i))).symm))

theorem zeroSymplecticCentralizerGroupEquiv_matrix (ε c : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (hc : ∀ i, 0 < c i)
    (g : Matrix.symplecticGroup Z ℝ × signedWeightedSymplecticCentralizerGroup ε c) :
    zeroSymplecticReindex (zeroSymplecticCentralizerGroupEquiv ε c hε hc g).val.val =
      Matrix.fromBlocks g.1.val 0 0 g.2.val.val := by
  have h : zeroSymplecticFormCentralizerReindex (fun i ↦ ε i * c i)
      (symplecticCentralizerUnitsEquiv
        (symplecticZeroExtendedRotation (Z := Z) (fun i ↦ ε i * c i))
        (zeroSymplecticCentralizerGroupEquiv ε c hε hc g)) =
    zeroCentralizerGroupEquiv (Matrix.J Z ℝ) (Matrix.J I ℝ)
      (signedWeightedSymplecticRotation ε c) (signedSymplecticRotationInverse ε c)
      (signedSymplecticRotation_mul_inverse ε c hε hc)
      (signedSymplecticRotation_inverse_mul ε c hε hc)
      ((MulEquiv.prodCongr symplecticFormUnitsEquiv
        (symplecticCentralizerUnitsEquiv (signedWeightedSymplecticRotation ε c))) g) := by
    simp only [zeroSymplecticCentralizerGroupEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    exact (zeroSymplecticFormCentralizerReindex (fun i ↦ ε i * c i)).apply_symm_apply _
  exact congrArg (fun A : orthogonalMatrixCentralizerGroup
    (Matrix.fromBlocks (Matrix.J Z ℝ) 0 0 (Matrix.J I ℝ))
    (zeroRotationExtension (signedWeightedSymplecticRotation ε c)) ↦ (A.val : N)) h

private def zeroSymplecticLieProductCoordinates (H : Matrix (I ⊕ I) (I ⊕ I) ℝ) :
    (LieAlgebra.Symplectic.sp Z ℝ × originalSymplecticLieCentralizer H) ≃ₗ⁅ℝ⁆
      (skewAdjointMatricesLieSubalgebra (Matrix.J Z ℝ) ×
        orthogonalMatrixCentralizer (Matrix.J I ℝ) H) where
  __ := (LinearEquiv.refl ℝ (LieAlgebra.Symplectic.sp Z ℝ)).prodCongr
    (symplecticLieCentralizerFormEquiv H).toLinearEquiv
  map_lie' {X Y} := Prod.ext rfl ((symplecticLieCentralizerFormEquiv H).map_lie X.2 Y.2)

def zeroSymplecticCentralizerLieEquiv (ε c : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (hc : ∀ i, 0 < c i) :
    (LieAlgebra.Symplectic.sp Z ℝ × signedWeightedSymplecticLeviLie ε c) ≃ₗ⁅ℝ⁆
      originalSymplecticLieCentralizer
        (symplecticZeroExtendedRotation (Z := Z) (fun i ↦ ε i * c i)) :=
  (zeroSymplecticLieProductCoordinates (Z := Z) (signedWeightedSymplecticRotation ε c)).trans
    ((zeroCentralizerLieEquiv (Matrix.J Z ℝ) (Matrix.J I ℝ)
        (signedWeightedSymplecticRotation ε c) (signedSymplecticRotationInverse ε c)
        (signedSymplecticRotation_mul_inverse ε c hε hc)
        (signedSymplecticRotation_inverse_mul ε c hε hc)).trans
      ((zeroSymplecticFormLieCentralizerReindex (fun i ↦ ε i * c i)).symm.trans
        (symplecticLieCentralizerFormEquiv
          (symplecticZeroExtendedRotation (Z := Z) (fun i ↦ ε i * c i))).symm))

theorem zeroSymplecticCentralizerLieEquiv_matrix (ε c : I → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (hc : ∀ i, 0 < c i)
    (X : LieAlgebra.Symplectic.sp Z ℝ × signedWeightedSymplecticLeviLie ε c) :
    zeroSymplecticReindex (zeroSymplecticCentralizerLieEquiv ε c hε hc X).val.val =
      Matrix.fromBlocks X.1.val 0 0 X.2.val.val := by
  have h : zeroSymplecticFormLieCentralizerReindex (fun i ↦ ε i * c i)
      (symplecticLieCentralizerFormEquiv
        (symplecticZeroExtendedRotation (Z := Z) (fun i ↦ ε i * c i))
        (zeroSymplecticCentralizerLieEquiv ε c hε hc X)) =
    zeroCentralizerLieEquiv (Matrix.J Z ℝ) (Matrix.J I ℝ)
      (signedWeightedSymplecticRotation ε c) (signedSymplecticRotationInverse ε c)
      (signedSymplecticRotation_mul_inverse ε c hε hc)
      (signedSymplecticRotation_inverse_mul ε c hε hc)
      (zeroSymplecticLieProductCoordinates (Z := Z) (signedWeightedSymplecticRotation ε c) X) := by
    simp only [zeroSymplecticCentralizerLieEquiv, LieEquiv.trans_apply, LieEquiv.apply_symm_apply]
    exact (zeroSymplecticFormLieCentralizerReindex (fun i ↦ ε i * c i)).apply_symm_apply _
  exact congrArg (fun A : orthogonalMatrixCentralizer
    (Matrix.fromBlocks (Matrix.J Z ℝ) 0 0 (Matrix.J I ℝ))
    (zeroRotationExtension (signedWeightedSymplecticRotation ε c)) ↦ A.val) h

end ClassicalFPP.SectionFour
