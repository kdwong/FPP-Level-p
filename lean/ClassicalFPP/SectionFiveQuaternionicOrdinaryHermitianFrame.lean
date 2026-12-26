import ClassicalFPP.SectionFiveQuaternionicOrdinaryEigenFrame
import ClassicalFPP.SectionFiveQuaternionicRealForm
import Mathlib.Tactic.Ring

/-! The original quaternionic signature form in the common split eigenframe. -/

noncomputable section
open Matrix ClassicalFPP.SectionSix
open scoped BigOperators
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
local notation "K" => (Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s)
local notation "V" => Fin s ⊕ Fin s → ℂ
local notation "Z" => Fin m ⊕ Fin m → ℂ
local notation "C" => quaternionicOrdinaryDefiningBlockCoordinates s m
local notation "E" => quaternionicOrdinaryEigenCoordinates s m
local notation "D" => quaternionicOrdinaryLineSign s
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "H" => (doubledRealForm (Matrix.diagonal ε)).map (algebraMap ℝ ℂ)

private theorem defining_hermitian_blocks (v w : K → ℂ) :
    star v ⬝ᵥ (H).mulVec w =
      star ((C) v).1 ⬝ᵥ ((C) w).1 +
        star ((C) v).2.1 ⬝ᵥ ((C) w).2.1 -
          star ((C) v).2.2 ⬝ᵥ ((C) w).2.2 := by
  rw [quaternionicSignatureForm_complex]
  simp [Matrix.mulVec_diagonal,
    quaternionicOrdinaryDefiningBlockCoordinates_apply, dotProduct,
    Fintype.sum_sum_type, Fin.sum_univ_add, signaturePlaneSign,
    Finset.sum_neg_distrib]
  ring

private theorem paired_hermitian_cross (u w : V × Z × V) :
    let P := pairedSplitEigenCoordinates (D) (quaternionicOrdinaryLineSign_involutive s)
    star (P u).1 ⬝ᵥ (P w).2.2 + star (P u).2.2 ⬝ᵥ (P w).1 =
      star u.1 ⬝ᵥ w.1 - star u.2.2 ⬝ᵥ w.2.2 := by
  intro P
  simp only [dotProduct, Pi.star_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases i with i | i <;>
    simp [P, pairedSplitEigenCoordinates, quaternionicOrdinaryLineSign, smul_eq_mul] <;>
    ring

/-- In the prescribed common eigenframe, the original quaternionic
Hermitian signature form pairs the positive and negative line coordinates
and is positive definite on the residual defining space. -/
theorem quaternionicOrdinaryEigenCoordinates_hermitian (v w : K → ℂ) :
    star v ⬝ᵥ (H).mulVec w =
      star ((E) v).1 ⬝ᵥ ((E) w).2.2 +
        star ((E) v).2.1 ⬝ᵥ ((E) w).2.1 +
          star ((E) v).2.2 ⬝ᵥ ((E) w).1 := by
  have h := paired_hermitian_cross s m ((C) v) ((C) w)
  change star ((E) v).1 ⬝ᵥ ((E) w).2.2 +
    star ((E) v).2.2 ⬝ᵥ ((E) w).1 =
      star ((C) v).1 ⬝ᵥ ((C) w).1 - star ((C) v).2.2 ⬝ᵥ ((C) w).2.2 at h
  have hr : ((E) v).2.1 = ((C) v).2.1 := rfl
  have hr' : ((E) w).2.1 = ((C) w).2.1 := rfl
  rw [defining_hermitian_blocks, hr, hr']
  calc
    _ = (star ((C) v).1 ⬝ᵥ ((C) w).1 - star ((C) v).2.2 ⬝ᵥ ((C) w).2.2) +
        star ((C) v).2.1 ⬝ᵥ ((C) w).2.1 := by ring
    _ = _ := by rw [← h]; ring

end ClassicalFPP.SectionFive
