import ClassicalFPP.ComplexMomentsShift
import Mathlib.Tactic.Module

/-! Coupled difference equations for the normalized integrals. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ComplexMoments
open SphericalMoments

variable {a : ℝ} {x y : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {P T : Module.End ℂ V} {u : ℕ → ℕ → V}

/-- The horizontal second-order operator $P$ and the infinitesimal
circle action $T$ give one difference equation for each exponent. -/
structure Recurs (a : ℝ) (P T : Module.End ℂ V) (u : ℕ → ℕ → V) : Prop where
  base : T (u 0 0) = 0
  right : ∀ m n : ℕ, P (u m n) + (n:ℂ) • T (u m n) =
    ((n:ℂ) * (n+a)) • (u m n - u m (n-1))
  left : ∀ m n : ℕ, P (u m n) - ((m:ℂ)+a) • T (u m n) =
    ((m:ℂ) * (m+a)) • (u m n - u (m-1) n)

theorem Recurs.sub {v : ℕ → ℕ → V} (h : Recurs a P T u) (k : Recurs a P T v) :
    Recurs a P T (fun m n ↦ u m n - v m n) where
  base := by rw [map_sub,h.base,k.base,sub_zero]
  right m n := by
    rw [map_sub,map_sub,smul_sub,← add_sub_add_comm,h.right,k.right,← smul_sub,
      sub_sub_sub_comm]
  left m n := by
    rw [map_sub,map_sub,smul_sub,sub_sub_sub_comm,h.left,k.left,← smul_sub,
      sub_sub_sub_comm]

theorem Recurs.add {v : ℕ → ℕ → V} (h : Recurs a P T u) (k : Recurs a P T v) :
    Recurs a P T (fun m n ↦ u m n + v m n) where
  base := by rw [map_add,h.base,k.base,add_zero]
  right m n := by
    rw [map_add,map_add,smul_add,add_add_add_comm,h.right,k.right,← smul_add,
      sub_add_sub_comm]
  left m n := by
    rw [map_add,map_add,smul_add,add_sub_add_comm,h.left,k.left,← smul_add,
      sub_add_sub_comm]

/-- A joint eigenvector of bidegree $(p,q)$ gives a solution with its
first nonzero entry at the pair $(q,p)$. -/
theorem of_bidegree (ha : 0 ≤ a) (p q : ℕ) {v : V}
    (ht : T v = ((p:ℂ)-q) • v) (hp : P v = ((p:ℂ) * (a+q)) • v) :
    Recurs a P T (fun m n ↦ quotient a p q m n • v) where
  base := by
    by_cases h : 0 < p ∨ 0 < q
    · rw [quotient_zero h,zero_smul,map_zero]
    have h₁ : p = 0 := by omega
    have h₂ : q = 0 := by omega
    rw [map_smul,ht,h₁,h₂,sub_self,zero_smul,smul_zero]
  right m n := by
    rw [map_smul,map_smul,hp,ht,smul_smul,smul_smul,smul_smul,← add_smul,
      ← sub_smul,smul_smul]
    congr 1
    linear_combination -shift_second ha m n p q
  left m n := by
    rw [map_smul,map_smul,hp,ht,smul_smul,smul_smul,smul_smul,← sub_smul,
      ← sub_smul,smul_smul]
    congr 1
    linear_combination -shift_first ha m n p q

end ClassicalFPP.ComplexMoments
