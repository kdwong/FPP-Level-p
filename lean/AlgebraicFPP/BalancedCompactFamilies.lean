import SharedGK.Modules.Basic
import AlgebraicFPP.BalancedMatrixContraction

/-! Compact action on the coefficient families and their traces. -/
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

/-- The initial matrix has the given vector in every diagonal entry. -/
def initial (n : ℕ) (v : V) (i j : Fin n) : V := if i = j then v else 0

/-- The two indices both transform under the first compact factor.
The space $D$ records the prescribed action of the complementary factors. -/
def families (P Q : Operators) (p q : ℂ) (D : Submodule ℂ V) :
    Submodule ℂ (Family) where
  carrier := {t | WithLeft P p t t ∧ WithoutLeft Q q t 0 ∧ ∀ i j, t i j ∈ D}
  zero_mem' := by simp [WithLeft,WithoutLeft]
  add_mem' := by
    intro t u ht hu
    refine ⟨?_,?_,fun i j ↦ D.add_mem (ht.2.2 i j) (hu.2.2 i j)⟩
    · intro a b i j
      simp only [Pi.add_apply,map_add,ht.1 a b i j,hu.1 a b i j,smul_add]
      split_ifs <;> abel
    · intro a b i j
      simp only [Pi.add_apply,map_add,ht.2.1 a b i j,hu.2.1 a b i j,smul_add,Pi.zero_apply]
      split_ifs <;> abel
  smul_mem' := by
    intro r t ht
    refine ⟨?_,?_,fun i j ↦ D.smul_mem r (ht.2.2 i j)⟩
    · intro a b i j
      simp only [Pi.smul_apply,map_smul,ht.1 a b i j]
      split_ifs <;> simp [smul_add,smul_sub,smul_comm r p]
    · intro a b i j
      simp only [Pi.smul_apply,map_smul,ht.2.1 a b i j,Pi.zero_apply]
      split_ifs <;> simp [smul_comm r q]

variable {D : Submodule ℂ V} {B C P Q : Fin n → Fin n → Module.End ℂ V} {p q : ℂ} {t : Fin n → Fin n → V}

theorem initial_mem {v : V} (hp : Scalar P p v) (hq : Scalar Q q v)
    (hd : v ∈ D) : initial n v ∈ families P Q p q D := by
  refine ⟨?_,?_,fun i j ↦ by unfold initial; split; exact hd; exact D.zero_mem⟩
  · intro a b i j
    have he : (if i = b then initial n v a j else 0) =
        (if j = a then initial n v i b else 0) := by
      unfold initial
      split_ifs <;> simp_all
    rw [he,add_sub_cancel_right]
    unfold initial
    split <;> simp [hp a b]
  · intro a b i j
    simp only [Pi.zero_apply,ite_self,sub_zero]
    unfold initial
    split <;> simp [hq a b]

theorem contract_mem (B : Operators) (hB : ∀ i j, ∀ v ∈ D, B i j v ∈ D)
    (ht : ∀ i j, t i j ∈ D) (i j : J) : contract B t i j ∈ D := by
  rw [contract_apply]
  exact D.sum_mem fun l _ ↦ hB i l _ (ht l j)

theorem contracted_covariance (hb : Relations B P Q) (ht : t ∈ families P Q p q D) :
    WithLeft Q q (contract B t) 0 ∧ WithoutLeft P p (contract B t) (contract B t) := by
  have h₁ : WithLeft P p t t := ht.1
  have h₂ : WithoutLeft Q q t 0 := ht.2.1
  exact ⟨by simpa only [map_zero] using h₂.contract hb, h₁.contract hb⟩

theorem twice_mem (hb : Relations B P Q) (hc : Relations C Q P)
    (hB : ∀ i j, ∀ v ∈ D, B i j v ∈ D) (hC : ∀ i j, ∀ v ∈ D, C i j v ∈ D)
    (ht : t ∈ families P Q p q D) :
    contract C (contract B t) ∈ families P Q p q D := by
  obtain ⟨h₁,h₂⟩ := contracted_covariance hb ht
  exact ⟨h₂.contract hc,by simpa only [map_zero] using h₁.contract hc,
    contract_mem C hC (contract_mem B hB ht.2.2)⟩

theorem trace_scalar (ht : t ∈ families P Q p q D) :
    Scalar P p (∑ i, t i i) ∧ Scalar Q q (∑ i, t i i) ∧ (∑ i, t i i) ∈ D := by
  refine ⟨?_,?_,D.sum_mem fun i _ ↦ ht.2.2 i i⟩
  · intro a b
    rw [map_sum]
    simp only [ht.1 a b, sum_sub_distrib, sum_add_distrib]
    by_cases h : a = b <;> simp [h,smul_sum]
  · intro a b
    rw [map_sum]
    simp only [ht.2.1 a b,Pi.zero_apply,ite_self,sub_zero]
    by_cases h : a = b <;> simp [h,smul_sum]

end BalancedTrace

end ClassicalFPP
