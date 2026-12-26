import ClassicalFPP.SectionSixShapeWeight

/-! Cartan evaluations of the highest tensors in the two defining rows. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix
variable {s u n : ℕ}

/-- Extend the Cartan coordinates by zero on an unpaired axis. -/
def axisValue (x : Fin s → ℂ) (p : ℕ) := ∑ j, if j.val = p then x j else 0

theorem sum_axisValue (x : Fin s → ℂ) (p : ℕ) (a : Fin n → ℂ) :
    (∑ i, a i * axisValue x (p + i.val)) =
      ∑ j, if h : p ≤ j.val ∧ j.val < p + n then a ⟨j.val - p, by omega⟩ * x j else 0 := by
  simp only [axisValue, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · let i : Fin n := ⟨j.val - p, by omega⟩
    rw [Finset.sum_eq_single i]
    · rw [if_pos (by dsimp [i]; omega)]
    · intro k _ hk
      rw [if_neg (fun e ↦ hk (Fin.ext (show k.val = j.val - p by omega)))]
    · simp
  · exact Finset.sum_eq_zero fun i _ ↦ if_neg (by omega)

theorem vectorWeight_eval (x : Fin u → ℂ) (ε : ℕ) (negative : Bool) :
    (∑ i, (vectorWeight u ε negative i : ℂ) * x i) =
      axisValue (fun i ↦ (endSign ε negative i : ℂ) * x i) 0 := by
  simp [vectorWeight, axisValue, ite_mul]

namespace IntegralDatum
variable (R : IntegralDatum)

def planeValues (x : Fin s → ℂ) (i : Fin R.r) := axisValue x i.val

def lineValues (n : ℕ) (x : Fin s → ℂ) (δ : ℕ) (negative : Bool) (i : Fin n) :=
  axisValue (fun j ↦ (endSign δ negative j : ℂ) * x j) (R.r + i.val)

theorem shapeWeight_eval (n δ : ℕ) (negative : Bool) (x : Fin s → ℂ) :
    (∑ j, (R.shapeWeight n s δ negative j : ℂ) * x j) =
      (∑ i, R.lineValues n x δ negative i) + ∑ i, (R.l i : ℂ) * R.planeValues x i := by
  have hp := sum_axisValue x 0 (fun i ↦ (R.l i : ℂ))
  have hl := sum_axisValue (fun j ↦ (endSign δ negative j : ℂ) * x j) R.r (fun _ : Fin n ↦ (1 : ℂ))
  simp only [zero_add, Nat.sub_zero] at hp
  simp only [one_mul] at hl
  unfold lineValues planeValues
  rw [hl, hp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold shapeWeight
  split_ifs <;> first | omega | simp

end IntegralDatum

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P}
  (e : Basis (Fin u ⊕ Fin s) ℂ (Dual ℂ D.h))

theorem signedRows_eval (w : Fin u → ℤ) (w' : Fin s → ℤ) (H : D.h) :
    signedRows e w w' H = (∑ i, (w i : ℂ) * e (.inl i) H) +
      ∑ i, (w' i : ℂ) * e (.inr i) H := by
  rw [← e.sum_repr (signedRows e w w'), LinearMap.sum_apply, Fintype.sum_sum_type]
  simp only [signedRows, realCoordinateWeightMap_coefficients, Sum.elim_inl, Sum.elim_inr,
    Complex.ofReal_intCast, LinearMap.smul_apply, smul_eq_mul]

end ClassicalFPP.SectionSix
