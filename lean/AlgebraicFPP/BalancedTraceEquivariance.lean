import AlgebraicFPP.BalancedTraceExpansion

/-! Infinitesimal equivariance of the trace expansion on the two definite rows. -/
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
open Matrix
variable {L : Type} [DecidableEq L] [Fintype L] (u : PairedAxes (Fin n) L)
local notation "M" => Matrix L L ℂ

variable {P Q : Fin n → Fin n → Module.End ℂ V} {p q s : ℂ} {t : Fin n → Fin n → V}

theorem right_expansion (hs : s*s = 1) (ht : WithoutLeft P p t t)
    (a b : J) (X : M) :
    P a b (expansion u s t X) =
      (if a = b then p else 0) • expansion u s t X +
        expansion u s t ⁅u.unit s s a b,X⁆ := by
  have he (i j : J) : P a b (t i j) =
      (if a = b then p else 0) • t i j - (if j = a then t i b else 0) := by
    rw [ht a b i j,ite_smul,zero_smul]
  generalize hu : (if a = b then p else 0) = c at he ⊢
  rw [expansion_apply,expansion_apply,map_sum,smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [map_sum,map_smul,he,entry_right u hs,smul_sub,smul_ite,smul_zero,
    ite_smul,zero_smul,neg_smul,sum_sub_distrib,smul_sum]
  simp only [sum_ite_eq',mem_univ,if_true,← sub_eq_add_neg]
  congr 1
  exact sum_congr rfl fun j _ ↦ smul_comm _ _ _

theorem left_expansion (hs : s*s = 1) (ht : WithLeft Q q t 0)
    (a b : J) (X : M) :
    Q a b (expansion u s t X) =
      (if a = b then q else 0) • expansion u s t X +
        expansion u s t ⁅u.unit (-s) (-s) a b,X⁆ := by
  have he (i j : J) : Q a b (t i j) =
      (if a = b then q else 0) • t i j + (if i = b then t a j else 0) := by
    rw [ht a b i j,ite_smul,zero_smul]
    simp
  generalize hu : (if a = b then q else 0) = c at he ⊢
  have e (X : M) : expansion u s t X = ∑ j, ∑ i, entry u s i j X • t i j := by
    rw [expansion_apply,sum_comm]
  rw [e,e,map_sum,smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [map_sum,map_smul,he,entry_left u hs,smul_add,smul_ite,smul_zero,
    ite_smul,zero_smul,sum_add_distrib,smul_sum]
  simp only [sum_ite_eq',mem_univ,if_true]
  congr 1
  exact sum_congr rfl fun i _ ↦ smul_comm _ _ _

end BalancedTrace

end ClassicalFPP
