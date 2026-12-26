import ClassicalFPP.SectionFiveQuaternionicOrdinaryCanonicalFrame
import ClassicalFPP.SectionFiveQuaternionicOrdinaryHermitianFrame

/-! The original quaternionic Hermitian form in standard symplectic coordinates. -/

noncomputable section
open Matrix ClassicalFPP.SectionSix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
local notation "I" => Fin s ⊕ Fin s
local notation "A" => Fin m ⊕ I
local notation "K" => (Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s)
local notation "V" => I → ℂ
local notation "Z" => Fin m ⊕ Fin m → ℂ

/-- The original Hermitian signature form in the canonical symplectic
frame. It is the identity on the residual defining space and has the
line blocks $[0,J;-J,0]$ on the paired positive and negative axes. -/
def quaternionicOrdinaryCanonicalSignatureForm : Matrix (A ⊕ A) (A ⊕ A) ℂ :=
  let R : Matrix A A ℂ := Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 0
  let J : Matrix A A ℂ := Matrix.fromBlocks 0 0 0 (Matrix.J (Fin s) ℂ)
  Matrix.fromBlocks R J (-J) R

private theorem canonicalTuple_hermitian (u w : V × Z × V) :
    let C := quaternionicOrdinaryCanonicalTupleCoordinates s m
    star (C u) ⬝ᵥ (quaternionicOrdinaryCanonicalSignatureForm s m).mulVec (C w) =
      star u.1 ⬝ᵥ w.2.2 + star u.2.1 ⬝ᵥ w.2.1 + star u.2.2 ⬝ᵥ w.1 := by
  intro C
  let u' : A ⊕ A → ℂ := Sum.elim
    (Sum.elim (fun j ↦ u.2.1 (.inl j)) u.1)
    (Sum.elim (fun j ↦ u.2.1 (.inr j))
      (Sum.elim (fun i ↦ u.2.2 (.inr i)) (fun i ↦ -u.2.2 (.inl i))))
  let w' : A ⊕ A → ℂ := Sum.elim
    (Sum.elim (fun j ↦ w.2.1 (.inl j)) w.1)
    (Sum.elim (fun j ↦ w.2.1 (.inr j))
      (Sum.elim (fun i ↦ w.2.2 (.inr i)) (fun i ↦ -w.2.2 (.inl i))))
  change star u' ⬝ᵥ (quaternionicOrdinaryCanonicalSignatureForm s m).mulVec w' = _
  simp [u', w', quaternionicOrdinaryCanonicalSignatureForm, Matrix.J,
    Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.neg_mulVec,
    dotProduct, Fintype.sum_sum_type, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- The prescribed canonical symplectic frame preserves the original
quaternionic Hermitian form, with its exact transformed signature matrix. -/
theorem quaternionicOrdinaryCanonicalEigenCoordinates_hermitian (v w : K → ℂ) :
    let F := quaternionicOrdinaryCanonicalEigenCoordinates s m
    star (F v) ⬝ᵥ (quaternionicOrdinaryCanonicalSignatureForm s m).mulVec (F w) =
      star v ⬝ᵥ ((doubledRealForm
        (Matrix.diagonal (signaturePlaneSign (Fin (s + m)) (Fin s)))).map
          (algebraMap ℝ ℂ)).mulVec w := by
  intro F
  exact (canonicalTuple_hermitian s m
    (quaternionicOrdinaryEigenCoordinates s m v)
    (quaternionicOrdinaryEigenCoordinates s m w)).trans
      (quaternionicOrdinaryEigenCoordinates_hermitian s m v w).symm

end ClassicalFPP.SectionFive
