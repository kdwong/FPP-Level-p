import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryDeterminantTransfer

/-! Compact transformation of the two adjacent matrix families. -/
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

/-- Contraction of the adjacent matrix indices. -/
def contract (B : Operators) : Module.End ℂ (Family) where
  toFun t i j := ∑ l, B i l (t l j)
  map_add' t u := by ext; simp [sum_add_distrib]
  map_smul' a t := by ext; simp [smul_sum]

theorem contract_apply (B : Operators) (t : Family) (i j : J) :
    contract B t i j = ∑ l, B i l (t l j) := rfl

/-- The first index belongs to this compact factor. The last summand
is the dual action on the second index when it belongs to the same
factor, and is zero otherwise. -/
def WithLeft (P : Operators) (p : ℂ) (t z : Family) : Prop :=
  ∀ a b i j, P a b (t i j) = (if a = b then p • t i j else 0) +
    (if i = b then t a j else 0) - (if j = a then z i b else 0)

/-- The first index belongs to the other compact factor. -/
def WithoutLeft (P : Operators) (p : ℂ) (t z : Family) : Prop :=
  ∀ a b i j, P a b (t i j) = (if a = b then p • t i j else 0) -
    (if j = a then z i b else 0)

variable {B P Q : Fin n → Fin n → Module.End ℂ V} {p q : ℂ} {t z : Fin n → Fin n → V}

private theorem right_action (h : Relations B P Q) (a b i l : J) (u : V) :
    P a b (B i l u) = B i l (P a b u) - (if l = a then B i b u else 0) := by
  have e := LinearMap.congr_fun (h.right a b i l) u
  change P a b (B i l u) - B i l (P a b u) = _ at e
  rw [sub_eq_iff_eq_add'.mp e, sub_eq_add_neg]
  split <;> simp

private theorem left_action (h : Relations B P Q) (a b i l : J) (u : V) :
    Q a b (B i l u) = B i l (Q a b u) + (if i = b then B a l u else 0) := by
  have e := LinearMap.congr_fun (h.left a b i l) u
  change Q a b (B i l u) - B i l (Q a b u) = _ at e
  rw [sub_eq_iff_eq_add'.mp e]
  split <;> rfl

private theorem act_ite (A : Module.End ℂ V) {c : Prop} [Decidable c] (v : V) :
    A (if c then v else 0) = if c then A v else 0 := by
  split <;> simp

private theorem sum_choice (c : Prop) [Decidable c] (f : Fin n → V) :
    (∑ l, if c then f l else 0) = if c then ∑ l, f l else 0 := by
  split <;> simp_all

theorem WithLeft.contract (ht : WithLeft P p t z) (h : Relations B P Q) :
    WithoutLeft P p (BalancedTrace.contract B t) (BalancedTrace.contract B z) := by
  intro a b i j
  unfold WithLeft at ht
  simp only [contract_apply,map_sum,right_action h,ht,map_add,map_sub,
    act_ite,map_smul,map_zero,sum_add_distrib,sum_sub_distrib]
  simp only [sum_choice, ← smul_sum]
  simp
  <;> abel

theorem WithoutLeft.contract (ht : WithoutLeft Q q t z) (h : Relations B P Q) :
    WithLeft Q q (BalancedTrace.contract B t) (BalancedTrace.contract B z) := by
  intro a b i j
  unfold WithoutLeft at ht
  simp only [contract_apply,map_sum,left_action h,ht,map_sub,act_ite,
    map_smul,map_zero,sum_add_distrib,sum_sub_distrib]
  simp only [sum_choice, ← smul_sum]
  <;> abel

end BalancedTrace

end ClassicalFPP
