import ClassicalFPP.SectionFiveQuaternionicOrdinaryEigenFrame
import ClassicalFPP.MatrixDiagonalCentralizerSupport

/-! The original quaternionic split centralizer in the common eigenframe. -/

noncomputable section
open Matrix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
local notation "I" => Fin s ⊕ Fin s
local notation "J" => Fin m ⊕ Fin m
local notation "K" => (Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s)
local notation "L" => (I ⊕ J) ⊕ I
local notation "V" => I → ℂ
local notation "Z" => J → ℂ

private def tupleCoordinates : (L → ℂ) ≃ₗ[ℂ] (V × Z × V) :=
  (LinearEquiv.sumArrowLequivProdArrow (I ⊕ J) I ℂ ℂ).trans
    (((LinearEquiv.sumArrowLequivProdArrow I J ℂ ℂ).prodCongr (LinearEquiv.refl ℂ V)).trans
      (LinearEquiv.prodAssoc ℂ V Z V))

local notation "T" => tupleCoordinates s m

/-- The original common split eigenframe, indexed by its positive,
residual, and negative coordinates. -/
def quaternionicOrdinaryEigenFunctionCoordinates : (K → ℂ) ≃ₗ[ℂ] (L → ℂ) :=
  (quaternionicOrdinaryEigenCoordinates s m).trans (T).symm

local notation "F" => quaternionicOrdinaryEigenFunctionCoordinates s m

/-- Conjugation into the prescribed common eigenframe, on all defining matrices. -/
def quaternionicOrdinaryEigenMatrixCoordinates : Matrix K K ℂ ≃ₐ[ℂ] Matrix L L ℂ :=
  Matrix.toLinAlgEquiv'.trans (((F).conjAlgEquiv ℂ).trans LinearMap.toMatrixAlgEquiv')

local notation "Q" => quaternionicOrdinaryEigenMatrixCoordinates s m

theorem quaternionicOrdinaryEigenMatrixCoordinates_action (A : Matrix K K ℂ) (v : K → ℂ) :
    (F) (A.mulVec v) = ((Q) A).mulVec ((F) v) := by
  change (F) (A.mulVec v) = Matrix.toLinAlgEquiv'
    (LinearMap.toMatrixAlgEquiv' ((F).conjAlgEquiv ℂ (Matrix.toLinAlgEquiv' A))) ((F) v)
  rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  change (F) (A.mulVec v) = (F) (A.mulVec ((F).symm ((F) v)))
  rw [(F).symm_apply_apply]

/-- The real eigenvalues on the positive, residual, and negative coordinates. -/
def quaternionicOrdinarySplitEigenvalues (d : Fin s → ℝ) : L → ℝ :=
  Sum.elim (Sum.elim (Sum.elim d d) (fun _ ↦ 0))
    (Sum.elim (fun i ↦ -d i) (fun i ↦ -d i))

private theorem tuple_diagonal (d : Fin s → ℝ) (v : L → ℂ) :
    (T) (fun i ↦ (quaternionicOrdinarySplitEigenvalues s m d i : ℂ) * v i) =
      (quaternionicOrdinarySplitWeight s d ((T) v).1, (0 : Z),
        -quaternionicOrdinarySplitWeight s d ((T) v).2.2) := by
  apply Prod.ext
  · ext (i | i) <;> rfl
  · refine Prod.ext ?_ ?_
    · ext (i | i) <;> simp [tupleCoordinates, quaternionicOrdinarySplitEigenvalues]
    · ext (i | i) <;>
        simp [tupleCoordinates, quaternionicOrdinarySplitEigenvalues, quaternionicOrdinarySplitWeight]

private theorem eigenFunction_split_action (d : Fin s → ℝ) (v : K → ℂ) :
    (F) ((quaternionicResidualSplitElement s m d).val.val.mulVec v) =
      fun i ↦ (quaternionicOrdinarySplitEigenvalues s m d i : ℂ) * (F) v i := by
  apply (T).injective
  have h := quaternionicOrdinaryEigenCoordinates_split_action s m d v
  have hT := tuple_diagonal s m d ((F) v)
  simp only [quaternionicOrdinaryEigenFunctionCoordinates, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply] at hT ⊢
  exact h.trans hT.symm

/-- Every original real split element is the prescribed real diagonal
matrix in the same defining frame. -/
theorem quaternionicOrdinaryEigenMatrixCoordinates_split (d : Fin s → ℝ) :
    (Q) (quaternionicResidualSplitElement s m d).val.val =
      Matrix.diagonal (fun i ↦ (quaternionicOrdinarySplitEigenvalues s m d i : ℂ)) := by
  apply Matrix.toLinAlgEquiv'.injective
  apply LinearMap.ext
  intro w
  let v := (F).symm w
  have he := (quaternionicOrdinaryEigenMatrixCoordinates_action s m
    (quaternionicResidualSplitElement s m d).val.val v).symm.trans
      (eigenFunction_split_action s m d v)
  change ((Q) (quaternionicResidualSplitElement s m d).val.val).mulVec w =
    (Matrix.diagonal (fun i ↦ (quaternionicOrdinarySplitEigenvalues s m d i : ℂ))).mulVec w
  funext j
  simpa only [v, LinearEquiv.apply_symm_apply, Matrix.mulVec_diagonal] using congrFun he j

/-- The full original split centralizer has no coefficients between
unequal split eigenspaces. This is the Section 4 diagonal-centralizer theorem
in the prescribed quaternionic frame. -/
theorem quaternionicOrdinarySplitCentralizer_support
    (d : Fin s → ℝ) (A : Matrix K K ℂ)
    (hA : Commute A (quaternionicResidualSplitElement s m d).val.val)
    (i j : L)
    (hij : quaternionicOrdinarySplitEigenvalues s m d i ≠
      quaternionicOrdinarySplitEigenvalues s m d j) : (Q) A i j = 0 := by
  have he : Commute ((Q) A) ((Q) (quaternionicResidualSplitElement s m d).val.val) := by
    change (Q) A * (Q) _ = (Q) _ * (Q) A
    simpa only [map_mul] using congrArg (Q) hA.eq
  rw [quaternionicOrdinaryEigenMatrixCoordinates_split] at he
  exact (SectionFour.commute_realDiagonal_iff_support
    (quaternionicOrdinarySplitEigenvalues s m d) ((Q) A)).mp he i j hij

end ClassicalFPP.SectionFive
