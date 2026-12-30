import AlgebraicFPP.BalancedCompactFamilies
import AlgebraicFPP.BalancedTransitions

/-! The triangular recurrence for diagonal entries of a contracted family. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace ClassicalFPP
namespace BalancedTrace

open UnitaryDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

local notation "J" => Fin n
local notation "Family" => Fin n → Fin n → V
local notation "Operators" => Fin n → Fin n → Module.End ℂ V
variable [Module ℝ V] [IsScalarTower ℝ ℂ V]

def diagonal (f : V →ₗ[ℝ] ℝ) : (Family) →ₗ[ℝ] (Fin n → ℝ) where
  toFun t i := f (t i i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem diagonal_apply (f : V →ₗ[ℝ] ℝ) (t : Family) (i : J) :
    diagonal f t i = f (t i i) := rfl

/-- Values at the identity of the two triangular combinations of
definite matrix units in the split Borel. -/
structure Evaluation (B P Q : Operators) (p : ℂ) (f : V →ₗ[ℝ] ℝ)
    (x : Fin n → ℝ) (a : ℝ) : Prop where
  upper : ∀ i j, i ≤ j → ∀ u, f (B i j u) + f (P i j u) =
    if i = j then (x i + ((n - (i.val + 1) : ℕ) : ℝ) + a) * f u + f (p • u) else 0
  lower : ∀ i j, j < i → ∀ u, f (B i j u) = f (Q i j u)

variable {B P Q : Fin n → Fin n → Module.End ℂ V} {p q : ℂ} {f : V →ₗ[ℝ] ℝ}
  {x : Fin n → ℝ} {a : ℝ} {t z w : Fin n → Fin n → V}

private theorem count (i : Fin n) :
    ((univ.filter (fun l ↦ i ≤ l)).card : ℝ) =
      ((n - (i.val + 1) : ℕ) : ℝ) + 1 := by
  have he : univ.filter (fun l ↦ i ≤ l) = Ici i := by ext; simp
  rw [he,Fin.card_Ici,show n - i.val = n - (i.val + 1) + 1 by omega]
  simp

theorem Evaluation.term (h : Evaluation B P Q p f x a)
    (hp : WithLeft P p t z) (hq : WithoutLeft Q q t w) (i l : J) :
    f (B i l (t l i)) =
      (if l = i then (x i + ((n - (i.val + 1) : ℕ) : ℝ) + a) * f (t i i) else 0) +
      (f (z l l) - (if l < i then f (z l l) + f (w l l) else 0) -
        (if i ≤ l then f (t i i) else 0)) := by
  rcases lt_trichotomy l i with hli | he | hil
  · rw [h.lower i l hli, hq i l, if_neg hli.ne', if_pos rfl,
      if_neg hli.ne, if_pos hli, if_neg hli.not_ge]
    simp
    <;> ring
  · subst i
    have e := h.upper l l le_rfl (t l l)
    simp only [hp l l,↓reduceIte,map_sub,map_add] at e
    simp only [↓reduceIte,lt_self_iff_false,le_refl,sub_zero]
    linarith only [e]
  have e := h.upper i l hil.le (t l i)
  simp only [hp i l,if_neg hil.ne,↓reduceIte,map_sub,zero_add] at e
  rw [if_neg hil.ne',if_neg hil.not_gt,if_pos hil.le]
  linarith only [e]

theorem Evaluation.sum (h : Evaluation B P Q p f x a)
    (hp : WithLeft P p t z) (hq : WithoutLeft Q q t w) (i : J) :
    diagonal f (contract B t) i =
      (x i + a - 1) * f (t i i) + (∑ l, f (z l l)) -
        ∑ l with l < i, (f (z l l) + f (w l l)) := by
  rw [diagonal_apply,contract_apply,map_sum]
  simp only [h.term hp hq i,sum_add_distrib,sum_sub_distrib,
    sum_ite_eq',mem_univ,if_true,← sum_filter,sum_const,nsmul_eq_mul,count]
  ring

end BalancedTrace

end ClassicalFPP
