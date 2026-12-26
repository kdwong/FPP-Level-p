import ClassicalFPP.MatrixCentralizerHopfIdeal
import ClassicalFPP.SectionFiveQuaternionicProductDefining
import ClassicalFPP.SectionFiveQuaternionicContentGrading

/-! The compact product centralizer of the original content grading. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

open Matrix CategoryTheory ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {p q : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "K" => quaternionicCompactProductCoordinateAlgebra p q
local notation "B" => ℂ ⊗[ℝ] K
local notation "Idx" => (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)

/-- The matrix of the content grading in the original complexified
symplectic defining representation. -/
def quaternionicContentMatrix (α : Weight p) (β : Weight q) : Matrix Idx Idx ℂ :=
  (quaternionicSymplecticComplexification ε hε
    (quaternionicContentGrading α β)).val

/-- The Hopf ideal of the centralizer of the actual content-grading matrix
inside the original compact product coordinate algebra. -/
def quaternionicContentCentralizerHopfIdeal (α : Weight p) (β : Weight q) :
    TauCeti.HopfIdeal ℂ B := by
  letI := quaternionicCompactProductDefining p q
  exact coefficientMatrixCentralizerHopfIdeal
    (A := B)
    (I := (Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q))
    (quaternionicContentMatrix α β)

theorem quaternionicContentCentralizerHopfIdeal_toIdeal
    (α : Weight p) (β : Weight q) :
    (quaternionicContentCentralizerHopfIdeal α β).toIdeal =
      matrixCentralizerIdeal (quaternionicCompactProductMatrix p q)
        (quaternionicContentMatrix α β) := by
  unfold quaternionicContentCentralizerHopfIdeal
  letI := quaternionicCompactProductDefining p q
  have hM : TauCeti.Comodule.coefficientMatrix (C := B) (Pi.basisFun ℂ Idx) =
      quaternionicCompactProductMatrix p q := by
    change rationalDefiningCoefficientMatrix (quaternionicCompactProductDefining p q) = _
    exact quaternionicCompactProductDefining_coefficients p q
  have h := coefficientMatrixCentralizerHopfIdeal_toIdeal_eq
    (A := B) (I := Idx) (quaternionicContentMatrix α β)
  rw [hM] at h
  exact h

/-- The complex coordinate Hopf algebra of the compact content centralizer. -/
abbrev quaternionicContentCompactLeviCoordinateAlgebra
    (α : Weight p) (β : Weight q) : CommHopfAlgCat ℂ :=
  CommHopfAlgCat.quotient (CommHopfAlgCat.of ℂ B)
    (quaternionicContentCentralizerHopfIdeal α β)

/-- The quotient restriction from the original complexified compact product. -/
def quaternionicContentCompactLeviRestriction
    (α : Weight p) (β : Weight q) :
    CommHopfAlgCat.of ℂ B ⟶ quaternionicContentCompactLeviCoordinateAlgebra α β :=
  CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of ℂ B)
    (quaternionicContentCentralizerHopfIdeal α β)

theorem quaternionicContentCompactLeviRestriction_surjective
    (α : Weight p) (β : Weight q) :
    Function.Surjective (quaternionicContentCompactLeviRestriction α β).hom :=
  CommHopfAlgCat.mkQuotient_surjective (CommHopfAlgCat.of ℂ B)
    (quaternionicContentCentralizerHopfIdeal α β)

end ClassicalFPP.SectionFive
