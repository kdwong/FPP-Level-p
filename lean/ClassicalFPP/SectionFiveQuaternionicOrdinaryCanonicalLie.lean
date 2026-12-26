import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalSplit
import ClassicalFPP.SkewAdjointMatrixFrame

/-! The original symplectic Lie algebra in the canonical split coordinates. -/

noncomputable section
open Matrix LieAlgebra
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable (s m : ℕ)
local notation "O" => Fin (s + m) ⊕ Fin s
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "F" => quaternionicOrdinaryCanonicalEigenCoordinates s m
local notation "Ω" B => Matrix.toBilin' (Matrix.J B ℂ)

private theorem canonical_pullback_form :
    (Ω A).compl₁₂ (F).toLinearMap (F).toLinearMap = Ω O := by
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  exact quaternionicOrdinaryCanonicalEigenCoordinates_form s m v w

/-- The prescribed canonical frame identifies the whole original complex
symplectic Lie algebra with the standard residual-first symplectic Lie algebra. -/
def quaternionicOrdinaryCanonicalLieEquiv :
    Symplectic.sp O ℂ ≃ₗ⁅ℂ⁆ Symplectic.sp A ℂ :=
  (skewAdjointMatrixEndEquiv (Matrix.J O ℂ)).trans
    ((LieEquiv.ofEq _ _ (by rw [canonical_pullback_form s m])).trans
      ((skewAdjointLieSubalgebraEquiv (Ω A) (F)).trans
        (skewAdjointMatrixEndEquiv (Matrix.J A ℂ)).symm))

/-- This Lie equivalence is the defining change of coordinates, on every
matrix and every defining vector. -/
theorem quaternionicOrdinaryCanonicalLieEquiv_action
    (X : Symplectic.sp O ℂ) (v : O ⊕ O → ℂ) :
    (F) (X.val.mulVec v) =
      (quaternionicOrdinaryCanonicalLieEquiv s m X).val.mulVec ((F) v) := by
  have h : Matrix.toLinAlgEquiv' (quaternionicOrdinaryCanonicalLieEquiv s m X).val =
      (F).lieConj (Matrix.toLinAlgEquiv' X.val) := by
    change Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv'
      ((F).lieConj (Matrix.toLinAlgEquiv' X.val))) = _
    exact Matrix.toLinAlgEquiv'_toMatrixAlgEquiv' _
  change (F) (X.val.mulVec v) =
    Matrix.toLinAlgEquiv' (quaternionicOrdinaryCanonicalLieEquiv s m X).val ((F) v)
  rw [h]
  change (F) (X.val.mulVec v) = (F) (X.val.mulVec ((F).symm ((F) v)))
  rw [(F).symm_apply_apply]

/-- Every member of the original real split family becomes its specified
signed real diagonal in the same symplectic Lie equivalence. -/
theorem quaternionicOrdinaryCanonicalLieEquiv_split (d : Fin s → ℝ) :
    (quaternionicOrdinaryCanonicalLieEquiv s m
      (quaternionicResidualSplitElement s m d).val).val =
        Matrix.diagonal (fun i ↦ (quaternionicOrdinaryCanonicalSplitEigenvalues s m d i : ℂ)) := by
  apply Matrix.toLinAlgEquiv'.injective
  apply LinearMap.ext
  intro w
  let v := (F).symm w
  have h := (quaternionicOrdinaryCanonicalLieEquiv_action s m
    (quaternionicResidualSplitElement s m d).val v).symm.trans
      (quaternionicOrdinaryCanonicalEigenCoordinates_split_action s m d v)
  change (quaternionicOrdinaryCanonicalLieEquiv s m
    (quaternionicResidualSplitElement s m d).val).val.mulVec w =
      (Matrix.diagonal (fun i ↦
        (quaternionicOrdinaryCanonicalSplitEigenvalues s m d i : ℂ))).mulVec w
  funext i
  simpa only [v, LinearEquiv.apply_symm_apply, Matrix.mulVec_diagonal] using congrFun h i

end ClassicalFPP.SectionFive
