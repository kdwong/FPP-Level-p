import ClassicalFPP.SectionFiveQuaternionicOrdinaryProductForms
import ClassicalFPP.HermitianMatrixFrame
import ClassicalFPP.SectionFiveQuaternionicLevi

/-! The original quaternionic real-form equation in the complete Levi product coordinates. -/

noncomputable section
open Matrix ClassicalFPP.SectionSix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
private local instance : LinearOrder (Fin (s + m) ⊕ Fin s) :=
  inferInstanceAs (LinearOrder (Fin (s + m) ⊕ₗ Fin s))
local notation "O" => Fin (s + m) ⊕ Fin s
local notation "A" => Fin m ⊕ (Fin s ⊕ Fin s)
local notation "P" => Σ _ : Fin s, Fin 1 ⊕ Fin 1
local notation "F" => quaternionicOrdinaryCanonicalEigenCoordinates s m
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)

/-- Preservation of the original quaternionic signature is equivalent
to preservation of its exact residual and line form in the complete
Section 4 product coordinates. -/
theorem quaternionicOrdinaryProductBlockCoordinates_real_iff
    (g : Matrix.symplecticGroup O ℂ) :
    g ∈ quaternionicSymplecticMatrixGroup ε ↔
      let Y := quaternionicOrdinaryProductBlockCoordinates s m g.val
      let H := quaternionicOrdinaryProductSignatureForm s m
      Y.conjTranspose * H * Y = H := by
  rw [quaternionicSymplecticMatrixGroup_mem]
  let R := (symplecticCoordinateReindex
    (quaternionicOrdinaryCanonicalPositiveIndices s m).symm).trans
      (quaternionicCompactBlockCoordinatesRing (Fin m) P ℂ)
  have hstar (X : Matrix (A ⊕ A) (A ⊕ A) ℂ) :
      R X.conjTranspose = (R X).conjTranspose := rfl
  have hH : R (quaternionicOrdinaryCanonicalSignatureForm s m) =
      quaternionicOrdinaryProductSignatureForm s m :=
    quaternionicOrdinaryProductSignatureForm_coordinates s m
  have hR (X : Matrix (A ⊕ A) (A ⊕ A) ℂ) :
      X.conjTranspose * quaternionicOrdinaryCanonicalSignatureForm s m * X =
          quaternionicOrdinaryCanonicalSignatureForm s m ↔
        (R X).conjTranspose * quaternionicOrdinaryProductSignatureForm s m * R X =
          quaternionicOrdinaryProductSignatureForm s m := by
    rw [← R.injective.eq_iff, map_mul, map_mul, hstar, hH]
  exact (matrixFrameAlgEquiv_preserves_hermitian_iff
    ((doubledRealForm (Matrix.diagonal ε)).map (algebraMap ℝ ℂ))
    (quaternionicOrdinaryCanonicalSignatureForm s m) (F)
    (quaternionicOrdinaryCanonicalEigenCoordinates_hermitian s m) g.val).symm.trans
      (hR (matrixFrameAlgEquiv (F) g.val))

end ClassicalFPP.SectionFive
