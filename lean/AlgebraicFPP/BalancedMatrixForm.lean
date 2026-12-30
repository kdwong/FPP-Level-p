import AlgebraicFPP.BalancedCompactFamilies

/-! The real part of the form on matrix families and the adjoint contraction. -/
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

def matrixForm (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    (Family) →ₗ[ℝ] (Family) →ₗ[ℝ] ℝ where
  toFun t :=
    { toFun := fun w ↦ ∑ i, ∑ j, H (t i j) (w i j)
      map_add' := by intros; simp [sum_add_distrib]
      map_smul' := by intros; simp [mul_sum] }
  map_add' := by intros; ext; simp [sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_sum]

variable {B C : Fin n → Fin n → Module.End ℂ V} {H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

theorem matrixForm_apply (t w : Family) :
    matrixForm H t w = ∑ i, ∑ j, H (t i j) (w i j) := rfl

theorem matrixForm_symm (hs : ∀ v w, H v w = H w v) (t w : Family) :
    matrixForm H t w = matrixForm H w t := by
  rw [matrixForm_apply,matrixForm_apply]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ hs _ _

theorem matrixForm_initial (v : V) (t : Family) :
    matrixForm H (initial n v) t = H v (∑ i, t i i) := by
  rw [matrixForm_apply,map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_eq_single i]
  · simp [initial]
  · intro j _ hj
    simp [initial,Ne.symm hj]
  simp

theorem matrixForm_adjoint (had : ∀ i j u v, H (B i j u) v = -H u (C j i v))
    (t w : Family) :
    matrixForm H (contract B t) w = -matrixForm H t (contract C w) := by
  simp only [matrixForm_apply,contract_apply,map_sum,LinearMap.sum_apply,had,
    sum_neg_distrib]
  congr 1
  have flip (f : Fin n → Fin n → Fin n → ℝ) :
      (∑ i, ∑ j, ∑ l, f i j l) = ∑ l, ∑ j, ∑ i, f i j l := by
    calc
      _ = ∑ i, ∑ l, ∑ j, f i j l := sum_congr rfl fun i _ ↦ sum_comm
      _ = ∑ l, ∑ i, ∑ j, f i j l := sum_comm
      _ = _ := sum_congr rfl fun l _ ↦ sum_comm
  exact flip (fun i j l ↦ H (t l j) (C l i (w i j)))

theorem matrixForm_twice (hs : ∀ v w, H v w = H w v)
    (had : ∀ i j u v, H (B i j u) v = -H u (C j i v)) (t w : Family) :
    matrixForm H (contract C (contract B t)) w =
      matrixForm H t (contract C (contract B w)) := by
  have h₁ := matrixForm_adjoint had t (contract B w)
  have h₂ := matrixForm_adjoint had w (contract B t)
  rw [matrixForm_symm hs (contract B w),h₁] at h₂
  exact (matrixForm_symm hs _ _).trans (neg_inj.mp h₂.symm)

end BalancedTrace

end ClassicalFPP
