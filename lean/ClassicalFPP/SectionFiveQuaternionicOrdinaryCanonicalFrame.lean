import ClassicalFPP.SectionFiveQuaternionicOrdinarySymplecticFrame

/-! The common original split frame with the standard symplectic form. -/

noncomputable section
open Matrix
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionFive

variable (s m : ℕ)
local notation "I" => Fin s ⊕ Fin s
local notation "J" => Fin m ⊕ Fin m
local notation "A" => Fin m ⊕ I
local notation "K" => (Fin (s + m) ⊕ Fin s) ⊕ (Fin (s + m) ⊕ Fin s)
local notation "V" => I → ℂ
local notation "Z" => J → ℂ
local notation "Ω" B => Matrix.toBilin' (Matrix.J B ℂ)

private def lineDualRotation : V ≃ₗ[ℂ] V where
  toFun v := Sum.elim (fun i ↦ v (.inr i)) (fun i ↦ -v (.inl i))
  invFun v := Sum.elim (fun i ↦ -v (.inr i)) (fun i ↦ v (.inl i))
  left_inv v := by ext (i | i) <;> simp
  right_inv v := by ext (i | i) <;> simp
  map_add' v w := by ext (i | i) <;> simp [add_comm]
  map_smul' c v := by ext (i | i) <;> simp

local notation "R" => lineDualRotation s

/-- The residual coordinates are put first, and the negative line
coordinates are changed to the symplectic duals of the positive coordinates. -/
def quaternionicOrdinaryCanonicalTupleCoordinates : (V × Z × V) ≃ₗ[ℂ] (A ⊕ A → ℂ) where
  toFun v := Sum.elim
    (Sum.elim (fun z ↦ v.2.1 (.inl z)) v.1)
    (Sum.elim (fun z ↦ v.2.1 (.inr z)) ((R) v.2.2))
  invFun v := (fun i ↦ v (.inl (.inr i)),
    Sum.elim (fun z ↦ v (.inl (.inl z))) (fun z ↦ v (.inr (.inl z))),
    (R).symm (fun i ↦ v (.inr (.inr i))))
  left_inv v := by
    refine Prod.ext rfl ?_
    refine Prod.ext ?_ ?_
    · ext (z | z) <;> rfl
    · exact (R).symm_apply_apply v.2.2
  right_inv v := by
    ext ((z | i) | (z | i))
    · rfl
    · rfl
    · rfl
    · exact congrFun ((R).apply_symm_apply (fun i ↦ v (.inr (.inr i)))) i
  map_add' v w := by
    ext ((z | i) | (z | i))
    · rfl
    · rfl
    · rfl
    · change (R) (v.2.2 + w.2.2) i = (R) v.2.2 i + (R) w.2.2 i
      rw [map_add]
      rfl
  map_smul' c v := by
    ext ((z | i) | (z | i))
    · rfl
    · rfl
    · rfl
    · change (R) (c • v.2.2) i = c • (R) v.2.2 i
      rw [map_smul]
      rfl

private theorem standard_form_apply {B : Type*} [Fintype B] [DecidableEq B]
    (v w : B ⊕ B → ℂ) :
    (Ω B) v w = (∑ i, v (.inr i) * w (.inl i)) - ∑ i, v (.inl i) * w (.inr i) := by
  simp [Matrix.toBilin'_apply', Matrix.J, Matrix.fromBlocks_mulVec,
    Matrix.one_mulVec, Matrix.neg_mulVec, dotProduct, Fintype.sum_sum_type,
    Finset.sum_neg_distrib, sub_eq_add_neg]
  abel

/-- The positive-negative pairing in the common eigenframe becomes
the standard symplectic form after the prescribed dual-coordinate change. -/
theorem quaternionicOrdinaryCanonicalTupleCoordinates_form (v w : V × Z × V) :
    let C := quaternionicOrdinaryCanonicalTupleCoordinates s m
    (Ω A) (C v) (C w) =
      (Ω (Fin s)) v.1 w.2.2 + (Ω (Fin m)) v.2.1 w.2.1 +
        (Ω (Fin s)) v.2.2 w.1 := by
  intro C
  simp [C, standard_form_apply, quaternionicOrdinaryCanonicalTupleCoordinates,
    lineDualRotation, Fintype.sum_sum_type, Finset.sum_neg_distrib]
  ring

/-- A standard symplectic frame for the whole original defining space,
with the residual factor preceding the two-dimensional line factors. -/
def quaternionicOrdinaryCanonicalEigenCoordinates : (K → ℂ) ≃ₗ[ℂ] (A ⊕ A → ℂ) :=
  (quaternionicOrdinaryEigenCoordinates s m).trans
    (quaternionicOrdinaryCanonicalTupleCoordinates s m)

/-- The common defining eigenframe is an isometry of the original
and standard symplectic forms, in every rank. -/
theorem quaternionicOrdinaryCanonicalEigenCoordinates_form (v w : K → ℂ) :
    let F := quaternionicOrdinaryCanonicalEigenCoordinates s m
    (Ω A) (F v) (F w) = (Ω (Fin (s + m) ⊕ Fin s)) v w := by
  intro F
  exact (quaternionicOrdinaryCanonicalTupleCoordinates_form s m
    (quaternionicOrdinaryEigenCoordinates s m v) (quaternionicOrdinaryEigenCoordinates s m w)).trans
      (quaternionicOrdinaryEigenCoordinates_form s m v w).symm

end ClassicalFPP.SectionFive
