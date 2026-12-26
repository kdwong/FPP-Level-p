import ClassicalFPP.SectionSevenLineRows
import ClassicalFPP.SectionSevenShiftCoordinates

/-! Constituents of the tensor of the defining representation
with a minimal spin type on a full compact factor. -/

noncomputable section
open Module ClassicalFPP.SectionSix
open ClassicalFPP.SectionFive (minusculeShift)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace ClassicalFPP.SectionSeven

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}

theorem full_spin_row (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1)
    (h : ∀ i, spinContent α β ε δ i = 0) :
    (∀ i, α i = 0) ∧ zeroRank α β ε δ = a := by
  refine ⟨fun i ↦ ((spin_zero_iff ha hb hd i).mp (h i)).1,?_⟩
  rw [← zeroRank_eq_card ha hb he hd]
  simp [h]

/-- Addition of a defining weight in the signed coordinates. -/
def addAxis (α : Weight a) : CompactRowIndex (Fin ε) (Fin a) → Fin a → ℤ :=
  Sum.elim (fun _ i ↦ (α i : ℤ)) (minusculeShift α)

/-- Dominance of a highest weight for one orthogonal row. -/
def RowChamber (ε : ℕ) (x : Fin a → ℝ) : Prop :=
  (∀ i j, i < j → |x j| ≤ x i) ∧ (ε = 1 → ∀ i, 0 ≤ x i)

theorem full_vector_row (he : ε ≤ 1) (hz : ∀ i, α i = 0)
    (s : CompactRowIndex (Fin ε) (Fin a))
    (h : RowChamber ε (spinCoordinate (addAxis α s))) :
    VectorRow ε α a (addAxis α s) := by
  rcases s with e | i | i
  · exact Or.inl (Or.inl ⟨by have := e.isLt; omega,rfl⟩)
  · refine Or.inr ⟨i,?_,hz i,rfl⟩
    by_contra hne
    let j : Fin a := ⟨0,by omega⟩
    have hji : j < i := by change 0 < i.val; omega
    have hx := h.1 j i hji
    norm_num [addAxis,minusculeShift,spinCoordinate,hz,hji.ne] at hx
  refine Or.inl (Or.inr ⟨?_,i,?_,hz i,rfl⟩)
  · by_contra hn
    have hx := h.2 (by omega) i
    norm_num [addAxis,minusculeShift,spinCoordinate,hz] at hx
  by_contra hn
  let j : Fin a := ⟨i.val + 1,by omega⟩
  have hij : i < j := Fin.lt_def.mpr (Nat.lt_succ_self _)
  have hx := (abs_nonneg _).trans (h.1 i j hij)
  norm_num [addAxis,minusculeShift,spinCoordinate,hz] at hx

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
  (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))

theorem shiftedRows_add_left (s : CompactRowIndex (Fin ε) (Fin a)) (z : Fin b → ℤ) :
    shiftedRows e (fun i ↦ α i) z + compactRowCartanWeight (fun i ↦ e (.inl i)) s =
      shiftedRows e (addAxis α s) z := by
  apply e.repr.injective
  ext k
  rcases k with k | k <;> rcases s with u | i | i <;>
    simp [addAxis,shiftedRows,realCoordinateWeightMap_coefficients,compactRowCartanWeight,
      minusculeShift,Finsupp.single_apply,eq_comm] <;> split_ifs <;> norm_num <;> ring

theorem shiftedRows_add_right (s : CompactRowIndex (Fin δ) (Fin b)) (w : Fin a → ℤ) :
    shiftedRows e w (fun j ↦ β j) + compactRowCartanWeight (fun j ↦ e (.inr j)) s =
      shiftedRows e w (addAxis β s) := by
  apply e.repr.injective
  ext k
  rcases k with k | k <;> rcases s with u | i | i <;>
    simp [addAxis,shiftedRows,realCoordinateWeightMap_coefficients,compactRowCartanWeight,
      minusculeShift,Finsupp.single_apply,eq_comm] <;> split_ifs <;> norm_num <;> ring

end ClassicalFPP.SectionSeven
