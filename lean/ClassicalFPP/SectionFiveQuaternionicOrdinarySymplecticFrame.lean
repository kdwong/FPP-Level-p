import ClassicalFPP.SectionFiveQuaternionicOrdinaryEigenFrame
import ClassicalFPP.PairedSplitFormCoordinates
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! The original symplectic form in the common quaternionic split eigenframe. -/

noncomputable section
open Matrix
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionFive

private theorem symplectic_form_apply {I : Type*} [Fintype I] [DecidableEq I]
    (v w : I ⊕ I → ℂ) :
    Matrix.toBilin' (Matrix.J I ℂ) v w =
      (∑ i, v (.inr i) * w (.inl i)) - ∑ i, v (.inl i) * w (.inr i) := by
  simp [Matrix.toBilin'_apply', Matrix.J, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec,
    dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib, sub_eq_add_neg]
  abel

variable (s m : ℕ)
local notation "K" => (Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s)
local notation "Ω" I => Matrix.toBilin' (Matrix.J I ℂ)
local notation "C" => quaternionicOrdinaryDefiningBlockCoordinates s m
local notation "E" => quaternionicOrdinaryEigenCoordinates s m

/-- Separating the original positive lines, residual coordinates and
negative lines preserves the direct sum of their original symplectic forms. -/
theorem quaternionicOrdinaryDefiningBlockCoordinates_form (v w : K → ℂ) :
    (Ω (Fin (s + m) ⊕ Fin s)) v w =
      (Ω (Fin s)) ((C) v).1 ((C) w).1 +
        (Ω (Fin m)) ((C) v).2.1 ((C) w).2.1 +
          (Ω (Fin s)) ((C) v).2.2 ((C) w).2.2 := by
  simp only [quaternionicOrdinaryDefiningBlockCoordinates_apply,
    symplectic_form_apply, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_sum_type, Fin.sum_univ_add]
  ring

/-- The fixed line sign reverses the original line symplectic form. -/
theorem quaternionicOrdinaryLineSign_form
    (v w : Fin s ⊕ Fin s → ℂ) :
    (Ω (Fin s)) (quaternionicOrdinaryLineSign s v) (quaternionicOrdinaryLineSign s w) =
      -(Ω (Fin s)) v w := by
  simp [symplectic_form_apply, quaternionicOrdinaryLineSign, sub_eq_add_neg, add_comm]

/-- In the prescribed split eigenframe, the original symplectic form
pairs positive and negative lines, and retains the residual symplectic form. -/
theorem quaternionicOrdinaryEigenCoordinates_form (v w : K → ℂ) :
    (Ω (Fin (s + m) ⊕ Fin s)) v w =
      (Ω (Fin s)) ((E) v).1 ((E) w).2.2 +
        (Ω (Fin m)) ((E) v).2.1 ((E) w).2.1 +
          (Ω (Fin s)) ((E) v).2.2 ((E) w).1 := by
  have h := pairedSplitEigenCoordinates_form (Ω (Fin s)) (Ω (Fin m))
    (quaternionicOrdinaryLineSign s) (quaternionicOrdinaryLineSign_involutive s)
    (quaternionicOrdinaryLineSign_form s) ((C) v) ((C) w)
  exact (quaternionicOrdinaryDefiningBlockCoordinates_form s m v w).trans h

end ClassicalFPP.SectionFive
