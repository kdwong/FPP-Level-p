import AlgebraicFPP.BalancedDiagonalTrace

/-! Specialization to the two successive compact types. -/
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

variable {B C P Q : Fin n → Fin n → Module.End ℂ V} {p q : ℂ} {f : V →ₗ[ℝ] ℝ}
  {x : Fin n → ℝ} {a : ℝ} {t : Fin n → Fin n → V} {D : Submodule ℂ V}

theorem Evaluation.first_eq (h : Evaluation B P Q p f x a)
    (ht : t ∈ families P Q p q D) :
    diagonal f (contract B t) = first x a (diagonal f t) := by
  ext i
  rw [h.sum ht.1 ht.2.1 i]
  change _ = (x i * f (t i i) - ∑ j with j < i, f (t j j)) +
    (a - 1) * f (t i i) + (∑ j, f (t j j)) * 1
  simp only [Pi.zero_apply,map_zero,add_zero]
  ring

theorem Evaluation.second_eq (h : Evaluation C Q P q f x (1 - a))
    (ht : WithLeft Q q t 0) (hp : WithoutLeft P p t t) :
    diagonal f (contract C t) = second x a (diagonal f t) := by
  ext i
  rw [h.sum ht hp i]
  change _ = (x i * f (t i i) - ∑ j with j < i, f (t j j)) - a * f (t i i)
  simp only [Pi.zero_apply,map_zero,zero_add,sum_const_zero]
  ring

theorem evaluated_twice (h : Evaluation B P Q p f x a)
    (h' : Evaluation C Q P q f x (1 - a)) (hb : Relations B P Q)
    (ht : t ∈ families P Q p q D) :
    diagonal f (contract C (contract B t)) = step x a (diagonal f t) := by
  obtain ⟨hu,hu'⟩ := contracted_covariance hb ht
  rw [h'.second_eq hu hu',h.first_eq ht]
  rfl

theorem diagonal_initial {v : V} (hf : f v = 1) :
    diagonal f (initial n v) = 1 := by
  ext i
  simp only [diagonal_apply,initial,↓reduceIte,hf,Pi.one_apply]

end BalancedTrace

end ClassicalFPP
