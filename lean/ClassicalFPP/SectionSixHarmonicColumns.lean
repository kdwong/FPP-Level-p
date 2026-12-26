import ClassicalFPP.SectionSixParameters
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! Saturation of the plane weights in the exterior columns of the Schur module. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix.IntegralDatum

variable (R : IntegralDatum)

/-- The two isotropic vectors of every real plane and the remaining
orthogonal real axes, in an eigenbasis for the rotations. -/
abbrev Axis := (Fin R.r ⊕ Fin R.r) ⊕ Fin R.f

def plusAxis : Fin R.r ↪ R.Axis :=
  ⟨fun i ↦ .inl (.inl i), fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)⟩

def minusAxis : Fin R.r ↪ R.Axis :=
  ⟨fun i ↦ .inl (.inr i), fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)⟩

def realAxis : Fin R.f ↪ R.Axis := Function.Embedding.inr

/-- Columns are numbered from zero. The last column is empty and is
included to allow a common bound even when the first row has length d+1. -/
abbrev Col := Fin (R.d + 2)

def rowsAt (j : R.Col) := Finset.univ.filter fun i ↦ j.val < R.l i

def planeAxes (j : R.Col) := (R.rowsAt j).map R.plusAxis

def columnHeight (j : R.Col) := (R.rowsAt j).card + if j = 0 then R.odd.card else 0

/-- A basis index in the tensor product of the column exterior powers. -/
abbrev Tableau := ∀ j : R.Col, Set.powersetCard R.Axis (R.columnHeight j)

variable {R}
namespace Tableau
variable (T : R.Tableau)

def occurrences (a : R.Axis) := Finset.univ.filter fun j ↦ a ∈ (T j).val

/-- The degree on a plane is the number of positive isotropic axes
minus the number of negative isotropic axes. -/
def planeWeight (i : Fin R.r) : ℤ :=
  ((T.occurrences (R.plusAxis i)).card : ℤ) - (T.occurrences (R.minusAxis i)).card

def Prescribed : Prop := ∀ i, (R.l i : ℤ) ≤ T.planeWeight i

theorem mem_occurrences (a : R.Axis) (j : R.Col) :
    j ∈ T.occurrences a ↔ a ∈ (T j).val := by simp [occurrences]

theorem full_column {j : R.Col} (hj : j ≠ 0) (hp : ∀ i, j.val < R.l i → R.plusAxis i ∈ (T j).val) :
    (T j).val = R.planeAxes j := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    exact hp i (Finset.mem_filter.mp hi).2
  rw [show (T j).val.card = R.columnHeight j from (T j).prop]
  simp [planeAxes, columnHeight, hj]

/-- Induction in the row number forces every positive plane axis into
each column of its row. No negative plane axis can then occur. -/
theorem plane_saturation (h : T.Prescribed) (i : Fin R.r) :
    (∀ j : R.Col, R.plusAxis i ∈ (T j).val ↔ j.val < R.l i) ∧
      (∀ j : R.Col, R.minusAxis i ∉ (T j).val) ∧ T.planeWeight i = R.l i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let m : R.Col := ⟨R.l i, by have := R.degrees i; omega⟩
    have hsub : T.occurrences (R.plusAxis i) ⊆ Finset.Iio m := by
      intro j hj
      rw [Finset.mem_Iio]
      by_contra hn
      have hle : R.l i ≤ j.val := le_of_not_gt hn
      have hj0 : j ≠ 0 := by
        intro he
        rw [he, Fin.val_zero] at hle
        have := R.degrees i
        omega
      have hcol : (T j).val = R.planeAxes j := by
        apply T.full_column hj0
        intro k hk
        have hki : k < i := lt_of_not_ge (fun hki ↦ hk.not_ge ((R.ordered hki).trans hle))
        exact ((ih k hki).1 j).mpr hk
      have hmem := (T.mem_occurrences _ _).mp hj
      rw [hcol, planeAxes, Finset.mem_map] at hmem
      obtain ⟨k, hk, he⟩ := hmem
      have hki := R.plusAxis.injective he
      subst k
      exact hn (Finset.mem_filter.mp hk).2
    have hc : (Finset.Iio m).card = R.l i := Fin.card_Iio m
    have hw := h i
    unfold planeWeight at hw
    have hle := Finset.card_le_card hsub
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hn : T.occurrences (R.minusAxis i) = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨fun j ↦ ?_, fun j hj ↦ ?_, ?_⟩
    · rw [← T.mem_occurrences, heq, Finset.mem_Iio]
      rfl
    · have := (T.mem_occurrences _ _).mpr hj
      rw [hn] at this
      exact Finset.notMem_empty _ this
    unfold planeWeight
    rw [heq, hc, hn, Finset.card_empty, Nat.cast_zero, sub_zero]

theorem other_columns (h : T.Prescribed) {j : R.Col} (hj : j ≠ 0) :
    (T j).val = R.planeAxes j :=
  T.full_column hj fun i hi ↦ ((T.plane_saturation h i).1 j).mpr hi

def realSubset := Finset.univ.filter fun i ↦ R.realAxis i ∈ (T 0).val

theorem first_column (h : T.Prescribed) :
    (T 0).val = R.planeAxes 0 ∪ T.realSubset.map R.realAxis := by
  ext x
  rcases x with (i | i) | i
  · rw [show Sum.inl (Sum.inl i) = R.plusAxis i from rfl, (T.plane_saturation h i).1]
    have hl : (0 : R.Col).val < R.l i := by have := R.degrees i; rw [Fin.val_zero]; omega
    exact iff_of_true hl (Finset.mem_union_left _
      (Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩))
  · have hh : Sum.inl (Sum.inr i) ∉ (T 0).val := (T.plane_saturation h i).2.1 0
    refine iff_of_false hh ?_
    intro hmem
    rcases Finset.mem_union.mp hmem with h | h
    · obtain ⟨k, _, he⟩ := Finset.mem_map.mp h
      exact Sum.inl_ne_inr (Sum.inl.inj he)
    obtain ⟨k, _, he⟩ := Finset.mem_map.mp h
    exact Sum.inr_ne_inl he
  simp [planeAxes, plusAxis, realSubset, realAxis]

theorem realSubset_card (h : T.Prescribed) : T.realSubset.card = R.odd.card := by
  have hd : Disjoint (R.planeAxes 0) (T.realSubset.map R.realAxis) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, he⟩ := Finset.mem_map.mp hy
    simp [plusAxis, realAxis] at he
  have hc : (T 0).val.card = R.columnHeight 0 := (T 0).prop
  rw [T.first_column h, Finset.card_union_of_disjoint hd] at hc
  simpa [planeAxes, columnHeight] using hc

theorem ext_of_realSubset {T U : R.Tableau} (hT : T.Prescribed) (hU : U.Prescribed)
    (he : T.realSubset = U.realSubset) : T = U := by
  funext j
  apply Subtype.ext
  by_cases hj : j = 0
  · subst j
    rw [T.first_column hT, U.first_column hU, he]
  rw [T.other_columns hT hj, U.other_columns hU hj]

end Tableau
end ClassicalFPP.SectionSix.IntegralDatum
