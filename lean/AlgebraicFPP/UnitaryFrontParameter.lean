import AlgebraicFPP.UnitaryPairedTrace

/-! The normalized split parameters of a balanced unitary block. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ} (d : UnitaryBlockDatum p q) (o : Fin (p+q) ≃ d.SplitSlot)
  (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "m" => (d.block k).topSize + (d.block k).bottomSize
local notation "I" => Fin (p+q)
local notation "G" => d.splitGram o
local notation "a₀" => paired d o k
local notation "M" => UnitaryMatrixLie p q

theorem front_lt_back (i j : Fin (r)) :
    (o ((a₀).first i)).2.val < (o ((a₀).last j)).2.val := by
  rw [order_first,order_last]
  change i.val < (front d k j).rev.val
  rw [Fin.val_rev]
  simp only [front]
  omega

theorem front_exponent (i : Fin (r)) :
    d.splitExponent (o ((a₀).first i)) = (d.block k).exponent i := by
  rw [order_first,UnitaryBlockDatum.splitExponent]
  simp only [front,dif_pos i.isLt]

theorem front_rho (hb : (d.block k).topSize = (d.block k).bottomSize) (i : Fin (r)) :
    (d.splitRho (o ((a₀).first i)) : ℂ) =
      (((r) - (i.val + 1) : ℕ) : ℂ) + 1/2 := by
  rw [order_first]
  have h : (((m) : ℕ) : ℂ) = 2 * (((r) - (i.val+1) : ℕ) : ℂ) + 2 * i.val + 2 := by
    exact_mod_cast (show (m) = 2 * ((r) - (i.val+1)) + 2 * i.val + 2 by omega)
  change ((((((m) : ℕ) : ℝ) - 1 - 2 * (i.val : ℝ)) / 2 : ℝ) : ℂ) = _
  push_cast
  push_cast at h
  linear_combination h / 2

/-- A weighted diagonal sum on the triangular combination of two
matrix units sees only the positive slot of the pair. -/
theorem triangular_trace (w : I → ℂ) (s : ℂ) (i j : Fin (r)) :
    (∑ x, w x * (((a₀).unit (-s) s i j + (a₀).unit s s i j) x x)) =
      if i = j then w ((a₀).first i) else 0 := by
  rw [(a₀).triangular_unit,Finset.sum_eq_single ((a₀).first i)]
  · simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.single_apply,
      ((a₀).separate i j).symm,(a₀).first.injective.eq_iff]
    by_cases h : i = j
    · simp [h]
    simp [h,Ne.symm h]
  · intro x _ hx
    simp [Matrix.single_apply,Ne.symm hx]
  simp

end UnitaryDeterminant

end ClassicalFPP
