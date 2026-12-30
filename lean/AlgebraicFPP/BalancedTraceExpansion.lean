import AlgebraicFPP.UnitaryBalancedBrackets
import AlgebraicFPP.BalancedMatrixContraction

/-! Recovery of a neighboring family by the trace pairing. -/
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

/-- Matrix coefficient dual to the noncompact unit with indices $i,j$. -/
def entry (s : ℂ) (i j : J) (X : M) : ℂ :=
  Matrix.trace (u.unit s (-s) j i * X)

/-- The trace pairing extends a family of vectors from the noncompact
matrix units to the whole matrix algebra. -/
def expansion (s : ℂ) (t : Family) : (M) →ₗ[ℂ] V where
  toFun X := ∑ i, ∑ j, entry u s i j X • t i j
  map_add' X Y := by simp [entry,mul_add,add_smul,sum_add_distrib]
  map_smul' c X := by
    simp only [entry,mul_smul_comm,trace_smul,smul_sum,smul_eq_mul,smul_smul,
      RingHom.id_apply]

theorem expansion_apply (s : ℂ) (t : Family) (X : M) :
    expansion u s t X = ∑ i, ∑ j, entry u s i j X • t i j := rfl

theorem expansion_unit {s : ℂ} (hs : s*s = 1) (t : Family) (a b : J) :
    expansion u s t (u.unit (-s) s a b) = t a b := by
  have he (i j : J) :
      entry u s i j (u.unit (-s) s a b) =
        if i = a then (if j = b then 1 else 0) else 0 := by
    rw [entry,u.unit_mul,trace_smul,u.unit_trace,neg_mul_neg,hs]
    split_ifs <;> norm_num
  rw [expansion_apply]
  simp [he,ite_smul]

private theorem entry_bracket (s : ℂ) (i j : J) (Y X : M) :
    entry u s i j ⁅Y,X⁆ = -Matrix.trace (⁅Y,u.unit s (-s) j i⁆ * X) := by
  rw [entry,Ring.lie_def,Ring.lie_def,mul_sub,sub_mul,trace_sub,trace_sub,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm _ Y]
  simp only [Matrix.mul_assoc]
  ring

theorem entry_right {s : ℂ} (hs : s*s = 1) (a b i j : J) (X : M) :
    entry u s i j ⁅u.unit s s a b,X⁆ = if j = b then -entry u s i a X else 0 := by
  have h := u.left_bracket (show (-s)*(-s) = 1 by simpa using hs) a b j i
  rw [neg_neg] at h
  rw [entry_bracket,h]
  split <;> simp [entry]

theorem entry_left {s : ℂ} (hs : s*s = 1) (a b i j : J) (X : M) :
    entry u s i j ⁅u.unit (-s) (-s) a b,X⁆ = if i = a then entry u s b j X else 0 := by
  have h := u.right_bracket (show (-s)*(-s) = 1 by simpa using hs) a b j i
  rw [neg_neg] at h
  rw [entry_bracket,h]
  split <;> simp [entry]

end BalancedTrace

end ClassicalFPP
