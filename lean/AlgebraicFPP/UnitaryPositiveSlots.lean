import AlgebraicFPP.UnitaryShiftIdentity
import AlgebraicFPP.UnitaryCompactSlots

/-! The determinant of the positive compact directions on the diagonal. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates

variable {p q : ℕ}
local notation "I" => Fin (p+q)
local notation "a₁" => (fun i : Fin p ↦ (finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q)))
local notation "a₂" => (fun j : Fin q ↦ (finSumFinEquiv (Sum.inr j : Fin p ⊕ Fin q)))
namespace UnitaryBlockDatum
variable (d : UnitaryBlockDatum p q)
variable {J : Type} [Fintype J] (e : J ≃ d.CompactSlot)

/-- The compact directions of strictly positive block height. -/
def positiveSlots : Finset J :=
  Finset.univ.filter fun j ↦
    d.coordinateBlock (e j).val.2 < d.coordinateBlock (e j).val.1

theorem slot_nonzero (a : d.CompactSlot) :
    ((blockHeight d a.val.1 : ℂ) - (blockHeight d a.val.2 : ℂ)).re ≠ 0 := by
  rw [Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re,sub_ne_zero]
  intro h
  exact a.property.2 (Fin.ext (Nat.cast_injective (R := ℝ) h))

theorem positiveSlots_eq : d.positiveSlots e =
    Finset.univ.filter fun j ↦
      0 < ((blockHeight d (e j).val.1 : ℂ) - (blockHeight d (e j).val.2 : ℂ)).re := by
  ext i
  simp only [positiveSlots,Finset.mem_filter,Complex.sub_re,Complex.ofReal_re,
    sub_pos,height_le]

theorem sum_positiveSlots (f : (I) → (I) → ℂ) :
    (∑ j ∈ d.positiveSlots e, f (e j).val.1 (e j).val.2) =
      ∑ i, ∑ j, if row p q i = row p q j ∧ d.coordinateBlock j < d.coordinateBlock i
        then f i j else 0 := by
  let U := Finset.univ.filter fun a : (I) × (I) ↦
    row p q a.1 = row p q a.2 ∧ d.coordinateBlock a.1 ≠ d.coordinateBlock a.2
  let g (a : (I) × (I)) := if d.coordinateBlock a.2 < d.coordinateBlock a.1
    then f a.1 a.2 else 0
  have hU (a : (I) × (I)) : a ∈ U ↔
      row p q a.1 = row p q a.2 ∧ d.coordinateBlock a.1 ≠ d.coordinateBlock a.2 := by
    simp [U]
  rw [positiveSlots,Finset.sum_filter]
  change (∑ j, g (e j).val) = _
  rw [e.sum_comp (fun a ↦ g a.val),← Finset.sum_subtype U hU g]
  unfold U
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : d.coordinateBlock j < d.coordinateBlock i
  · simp [g,h,h.ne']
  simp [g,h]

theorem positiveSlots_trace (b : (I) → ℂ) :
    (∑ j ∈ d.positiveSlots e, (b (e j).val.1 - b (e j).val.2)) = d.compactSum b :=
  d.sum_positiveSlots e fun i j ↦ b i - b j

end UnitaryBlockDatum

end ClassicalFPP
