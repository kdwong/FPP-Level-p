import ClassicalFPP.SphericalActiveDiagonalBlocks
import ClassicalFPP.SphericalActiveOrbitTraces

noncomputable section
open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace ClassicalFPP.SectionNine.ActiveBlock

attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {T : Type} [Fintype T] [DecidableEq T]
local notation "I" => Fin (n+1)
local notation "J" => Fin (n+1) × T
local notation "Small" => Matrix T T ℂ
local notation "PairMat" => Matrix (T ⊕ T) (T ⊕ T) ℂ
local notation "Full" => Matrix (Fin (n+1) × T) (Fin (n+1) × T) ℂ


/-- A Lie algebra automorphism fixing the central identity preserves
the trace pairing, including its restriction to the centre. -/
theorem trace_mul_fixed [Nonempty T] (e : (Full) ≃ₗ⁅ℂ⁆ (Full)) (h : e 1 = 1)
    (X Y : Full) :
    Matrix.trace (e X * e Y) = Matrix.trace (X * Y) := by
  have htr (Z : Full) : Matrix.trace (e Z) = Matrix.trace Z :=
    trace_fixed_of_one e.toLieHom h Z
  have hk := LieAlgebra.killingForm_of_equiv_apply e X Y
  rw [matrix_killing,matrix_killing,htr,htr,sub_left_inj] at hk
  have hn : (Fintype.card (Fin (n+1) × T) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hn) hk

theorem fixed_diagonal [Nonempty T] (e : (Full) ≃ₗ⁅ℂ⁆ (Full)) (h : e 1 = 1)
    (j : I) (hj : e (axis T j) = axis T j) (X : Full) :
    diagonal (e X) j = diagonal X j := by
  have ht := trace_mul_fixed e h X (axis T j)
  rw [hj] at ht
  rw [diagonal_trace,diagonal_trace,ht]

theorem pair_trace (i : Fin n) (X : Full) :
    Matrix.trace (compress i X) = Matrix.trace (X * pairAxis T i) := by
  rw [(pairAxis_supported i).trace_right,pairAxis_compress,Matrix.mul_one]

theorem fixed_pair_trace [Nonempty T] (e : (Full) ≃ₗ⁅ℂ⁆ (Full)) (h : e 1 = 1)
    (i : Fin n) (hi : e (pairAxis T i) = pairAxis T i) (X : Full) :
    Matrix.trace (compress i (e X)) = Matrix.trace (compress i X) := by
  have ht := trace_mul_fixed e h X (pairAxis T i)
  rw [hi] at ht
  rw [pair_trace,pair_trace,ht]

theorem fixed_pair_sum [Nonempty T] (e : (Full) ≃ₗ⁅ℂ⁆ (Full)) (h : e 1 = 1)
    (i : Fin n) (hi : e (pairAxis T i) = pairAxis T i) (X : Full) :
    diagonal (e X) i.castSucc + diagonal (e X) i.succ =
      diagonal X i.castSucc + diagonal X i.succ := by
  rw [← sum_traces,← sum_traces,fixed_pair_trace e h i hi]
end ClassicalFPP.SectionNine.ActiveBlock
