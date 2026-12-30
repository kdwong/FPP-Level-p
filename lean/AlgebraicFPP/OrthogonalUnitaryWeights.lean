import ClassicalFPP.SectionSevenTailWeights
import ClassicalFPP.SectionSixDirectionalRows

/-! The same two compact weight changes on the integral and
half-integral orthogonal lattices, in Sections 6 and 7. -/

noncomputable section
open Module LieAlgebra ClassicalFPP.SectionSix ClassicalFPP.SectionSeven
open ClassicalFPP.SectionFive (minusculeShift)
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP

variable {a b p q ε δ : ℕ} {α : Weight a} {β : Weight b}
  {d : UnitaryBlockDatum p q} {s : ℝ}
  {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P}
  (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
  (l : Fin p ↪o Fin a) (r : Fin q ↪o Fin b)

/-- The weight of the unitary factor on its specified compact planes. -/
def orthogonalUnitaryWeight (w : UnitaryWeight p q) : Dual ℂ D.h :=
  (∑ i, (w.top i : ℂ) • e (.inl (l i))) + ∑ j, (w.bottom j : ℂ) • e (.inr (r j))

theorem orthogonalUnitaryWeight_shift (w : UnitaryWeight p q)
    (u : UnitaryDirection) (i : Fin p) (j : Fin q) :
    orthogonalUnitaryWeight e l r (w.shift u i j) - orthogonalUnitaryWeight e l r w =
      if u = .plus then e (.inl (l i)) - e (.inr (r j))
      else e (.inr (r j)) - e (.inl (l i)) := by
  cases u <;> simp [orthogonalUnitaryWeight, UnitaryWeight.shift, add_smul, sub_smul,
    ite_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib] <;> abel

/-- The common translation by a half cancels in a difference
of two weights on the same compact Cartan. -/
theorem shiftedRows_sub_spinRows (w : Fin a → ℤ) (z : Fin b → ℤ) :
    shiftedRows e w z - spinRows e α β = signedRows e w z - integralRows e α β := by
  unfold spinRows integralRows shiftedRows signedRows
  rw [← map_sub, ← map_sub]
  congr 1
  funext k
  cases k <;> simp

private theorem unitary_shift_rows (α : Weight a) (β : Weight b)
    (w : UnitaryWeight p q) (u : UnitaryDirection) (i : Fin p) (j : Fin q) :
    orthogonalUnitaryWeight e l r (w.shift u i j) -
      orthogonalUnitaryWeight e l r w =
    shiftedRows e (minusculeShift α (if u = .plus then .inl (l i) else .inr (l i))) (minusculeShift β (if u = .plus then .inr (r j) else .inl (r j))) - spinRows e α β := by
  rw [orthogonalUnitaryWeight_shift]
  have h := shifted_pair_difference e α β
    (.inr (if u = .plus then .inl (l i) else .inr (l i)) :
      CompactRowIndex (Fin 0) (Fin a))
    (.inr (if u = .plus then .inr (r j) else .inl (r j)) :
      CompactRowIndex (Fin 0) (Fin b))
  refine Eq.trans ?_ h.symm
  cases u <;> simp [compactRowCartanWeight, sub_eq_add_neg, add_comm]

theorem SectionSeven.Position.unitary_shift (t : SectionSeven.Position α β ε δ d s)
    (w : UnitaryWeight p q) (u : UnitaryDirection) (i : Fin p) (j : Fin q) :
    orthogonalUnitaryWeight e t.top t.bottom (w.shift u i j) -
      orthogonalUnitaryWeight e t.top t.bottom w =
    shiftedRows e (t.topShift u i) (t.bottomShift u j) - spinRows e α β :=
  unitary_shift_rows e t.top t.bottom α β w u i j

theorem SectionSix.ChainPosition.unitary_shift (t : ChainPosition α β ε δ d s)
    (w : UnitaryWeight p q) (u : UnitaryDirection) (i : Fin p) (j : Fin q) :
    orthogonalUnitaryWeight e t.top t.bottom (w.shift u i j) -
      orthogonalUnitaryWeight e t.top t.bottom w =
    signedRows e (t.topShift u i) (t.bottomShift u j) - integralRows e α β := by
  rw [← shiftedRows_sub_spinRows]
  exact unitary_shift_rows e t.top t.bottom α β w u i j

end ClassicalFPP
