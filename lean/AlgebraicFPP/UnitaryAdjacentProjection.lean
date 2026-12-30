import AlgebraicFPP.UnitaryAdjacentParabolic

/-! Triangular evaluation in the rank-one corner at an adjacent pair of slots. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitarySingular
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type} [Fintype I] [DecidableEq I]
namespace Adjacent
variable (A : Adjacent I J)
local notation "M" => Matrix I I ℂ

/-- The initial block upper triangular subalgebra. -/
def Upper (X : M) : Prop :=
  ∀ i j, ¬ (A.block i = A.block j ∧ A.index i ≤ A.index j) → X i j = 0

/-- A compact projection supported on the two adjacent slots, with
nonzero entry in the unique additional position of the parabolic. -/
structure Corner where
  H : M
  square : H * H = H
  below : H A.last A.first ≠ 0
  rows : ∀ i j, i ≠ A.first → i ≠ A.last → H i j = 0
  cols : ∀ i j, j ≠ A.first → j ≠ A.last → H i j = 0

variable {A} {X : Matrix I I ℂ}

theorem Upper.supported (h : A.Upper X) : A.Supported X :=
  fun i j e ↦ h i j (fun hi ↦ e ⟨hi.1,Or.inl hi.2⟩)

theorem Upper.below (h : A.Upper X) : X A.last A.first = 0 := by
  apply h
  rintro ⟨_,he⟩
  have := A.next
  omega

namespace Corner
variable (P : A.Corner)
include P

theorem supported : A.Supported P.H := by
  intro i j he
  by_cases hi : i = A.first
  · subst i
    refine P.cols _ _ (fun e ↦ he ?_) (fun e ↦ he ?_)
    · subst j; exact ⟨rfl,.inl le_rfl⟩
    subst j
    exact ⟨A.same,.inl (by have := A.next; omega)⟩
  by_cases hj : i = A.last
  · subst i
    refine P.cols _ _ (fun e ↦ he ?_) (fun e ↦ he ?_)
    · subst j; exact ⟨A.same.symm,.inr ⟨rfl,rfl⟩⟩
    subst j; exact ⟨rfl,.inl le_rfl⟩
  exact P.rows _ _ hi hj

/-- A unique lower entry is removed by a scalar multiple of $H$. -/
theorem adjust (h : A.Supported X) : ∃ a : ℂ, A.Upper (X + a • P.H) := by
  refine ⟨-X A.last A.first / P.H A.last A.first,?_⟩
  intro i j he
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases e : A.allows i j
  · obtain ⟨rfl,rfl⟩ := e.2.resolve_left (fun hi ↦ he ⟨e.1,hi⟩)
    rw [div_mul_cancel₀ _ P.below,add_neg_cancel]
  rw [h i j e,P.supported i j e,mul_zero,add_zero]

/-- In degree minus one, adding $aH$ to make the matrix triangular
gives diagonal entry $a$ at the first slot and zero elsewhere. -/
theorem adjusted_trace (h : A.Upper X) {a : ℂ}
    (hl : P.H * X = a • P.H) (hr : X * P.H = X) (w : I → ℂ) :
    (∑ i, w i * X i i) = w A.first * a := by
  have ha := congrArg (fun Y : M ↦ Y A.last A.first) hl
  change (P.H * X) A.last A.first = (a • P.H) A.last A.first at ha
  rw [Matrix.mul_apply,Finset.sum_eq_single A.first,Matrix.smul_apply,smul_eq_mul,
    mul_comm a] at ha
  · have he := mul_left_cancel₀ P.below ha
    rw [Finset.sum_eq_single A.first,he]
    · intro i _ hi
      suffices X i i = 0 by rw [this,mul_zero]
      by_cases e : i = A.last
      · subst i
        have hb := congrArg (fun Y : M ↦ Y A.last A.first) hr
        change (X * P.H) A.last A.first = X A.last A.first at hb
        rw [h.below,Matrix.mul_apply,Finset.sum_eq_single A.last] at hb
        · exact (mul_eq_zero.mp hb).resolve_right P.below
        · intro j _ hj
          by_cases ej : j = A.first
          · rw [ej,h.below,zero_mul]
          rw [P.rows _ _ ej hj,mul_zero]
        simp
      rw [← hr,Matrix.mul_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [P.cols j i hi e,mul_zero]
    simp
  · intro i _ hi
    by_cases e : i = A.last
    · rw [e,h.below,mul_zero]
    rw [P.cols _ _ hi e,zero_mul]
  simp

end Corner
end Adjacent

end UnitarySingular

end ClassicalFPP
