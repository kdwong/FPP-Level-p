import AlgebraicFPP.UnitaryPositiveSlots

/-! The compact degree for the unitary block parabolic. -/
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

/-- The number of compact positive roots of the block parabolic
is exactly the degree prescribed for cohomological induction. -/
theorem positiveSlots_card : (d.positiveSlots e).card = d.inductionDegree := by
  have hc {α : Type} (s : Finset α) : (s.card : ℂ) = ∑ _i ∈ s, (1 : ℂ) := by
    rw [Finset.sum_const,nsmul_eq_mul,mul_one]
  have rows (f : (I) → ℂ) : (∑ i, f i) =
      (∑ i : Fin p, f (a₁ i)) + ∑ j : Fin q, f (a₂ j) := by
    rw [← Equiv.sum_comp (finSumFinEquiv : Fin p ⊕ Fin q ≃ (I)),Fintype.sum_sum_type]
  apply Nat.cast_injective (R := ℂ)
  rw [hc,d.sum_positiveSlots e (fun _ _ ↦ 1),inductionDegree,Nat.cast_add,hc,hc,
    Finset.sum_filter,Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [rows]
  simp [row,coordinateBlock]

end UnitaryBlockDatum

end ClassicalFPP
