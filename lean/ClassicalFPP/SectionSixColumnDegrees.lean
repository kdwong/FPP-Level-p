import ClassicalFPP.SectionSixHarmonicColumns
import ClassicalFPP.SectionSixDeformation

/-! Circle weights of the two local exchanges. The estimate is uniform
in the first-column height and hence in both Hodge extensions. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix.IntegralDatum
variable {R : IntegralDatum}

/-- A small-row exterior monomial in a basis adapted to the local
rotation and to the other plane rotations. -/
def hits (Y : R.Col → Finset (R.Axis)) (a : R.Axis) : ℕ :=
  ∑ j, if a ∈ Y j then 1 else 0

def furtherHits (Y : R.Col → Finset (R.Axis)) (a : R.Axis) : ℕ :=
  ∑ j ∈ Finset.univ.erase (0 : R.Col), if a ∈ Y j then 1 else 0

theorem hits_le (Y : R.Col → Finset (R.Axis)) (a : R.Axis) :
    hits (R := R) Y a ≤ 1 + furtherHits (R := R) Y a := by
  unfold hits furtherHits
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : R.Col))]
  split <;> omega

/-- Each row of length l contributes l-1 entries outside the first
column. -/
theorem further_area (R : IntegralDatum) :
    (∑ j ∈ Finset.univ.erase (0 : R.Col), (R.rowsAt j).card) = ∑ i, (R.l i - 1) := by
  have ht (j : R.Col) : (R.rowsAt j).card =
      ∑ i, if j.val < R.l i then 1 else 0 := by simp [rowsAt, Finset.sum_boole]
  simp_rw [ht]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let m : R.Col := ⟨R.l i, by have := R.degrees i; omega⟩
  have he : (Finset.univ.erase (0 : R.Col)).filter (fun j ↦ j.val < R.l i) =
      (Finset.Iio m).erase 0 := by
    ext j
    simp [Finset.mem_erase, Fin.lt_def, m]
  have h0 : (0 : R.Col) ∈ Finset.Iio m := by
    rw [Finset.mem_Iio]
    change 0 < R.l i
    have := R.degrees i
    omega
  rw [Finset.sum_boole, he, Finset.card_erase_of_mem h0, Fin.card_Iio]
  rfl

/-- In a single exterior column distinct positive rotation axes occupy
distinct positions. -/
theorem further_capacity {ι : Type*} (Y : R.Col → Finset (R.Axis))
    (hy : ∀ j, j ≠ 0 → (Y j).card = (R.rowsAt j).card)
    (a : ι ↪ R.Axis) (S : Finset ι) :
    ∑ i ∈ S, furtherHits (R := R) Y (a i) ≤ ∑ i, (R.l i - 1) := by
  unfold furtherHits
  rw [Finset.sum_comm, ← further_area R]
  apply Finset.sum_le_sum
  intro j hj
  rw [Finset.sum_boole, ← hy j (Finset.mem_erase.mp hj).1]
  let B := S.filter (fun i ↦ a i ∈ Y j)
  have hb : B.map a ⊆ Y j := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    exact (Finset.mem_filter.mp hi).2
  exact (Finset.card_map (f := a) (s := B)).symm.le.trans (Finset.card_le_card hb)

/-- Weight of a contributing torus monomial in the vector representation
of the large row tensored with the small-row column powers. The label
`none` is the local circle. The indices in A label unaffected planes.
The eigenvectors are ordered so that the selected circle weights are
nonnegative. -/
structure CircleMonomial (R : IntegralDatum) (A : Finset (Fin R.r)) (t : ℕ) where
  columns : R.Col → Finset (R.Axis)
  size : ∀ j, j ≠ 0 → (columns j).card = (R.rowsAt j).card
  positive : Option (Fin R.r) ↪ R.Axis
  negative : Option (Fin R.r) → R.Axis
  vector : Option (Fin R.r) → ℤ
  vector_weight : (∑ j, (vector j).toNat) ≤ 1
  local_weight : (t : ℤ) = vector none + hits (R := R) columns (positive none) -
    hits (R := R) columns (negative none)
  plane_weight : ∀ i ∈ A, (R.l i : ℤ) ≤ vector (some i) +
    (hits (R := R) columns (positive (some i)) : ℤ) -
    hits (R := R) columns (negative (some i))

namespace CircleMonomial
variable {A : Finset (Fin R.r)} {t : ℕ}

/-- Only one positive vector weight is available in total. The
large-row vector may contribute on an unaffected plane, in which
case it cannot also raise the weight on the local circle. -/
theorem bound (M : R.CircleMonomial A t) :
    t + (∑ i ∈ A, (R.l i - 1)) ≤ 2 + ∑ i, (R.l i - 1) := by
  let g := fun j ↦ furtherHits (R := R) M.columns (M.positive j)
  let b := fun j ↦ (M.vector j).toNat
  have he : t ≤ b none + g none + 1 := by
    have h₀ := hits_le (R := R) M.columns (M.positive none)
    have h₁ := M.local_weight
    dsimp only [b, g]
    omega
  have hl : (∑ i ∈ A, (R.l i - 1)) ≤ ∑ i ∈ A, (b (some i) + g (some i)) := by
    apply Finset.sum_le_sum
    intro i hi
    have h₀ := M.plane_weight i hi
    have h₁ := hits_le (R := R) M.columns (M.positive (some i))
    dsimp only [b, g]
    omega
  let s : Fin R.r ↪ Option (Fin R.r) := ⟨some, fun _ _ h ↦ Option.some.inj h⟩
  have hc : (∑ j ∈ insert none (A.map s), g j) ≤ ∑ i, (R.l i - 1) :=
    further_capacity (R := R) M.columns M.size M.positive _
  have hb : (∑ j ∈ insert none (A.map s), b j) ≤ 1 :=
    le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) M.vector_weight
  rw [Finset.sum_insert (by simp [s]), Finset.sum_map] at hc hb
  change g none + (∑ i ∈ A, g (some i)) ≤ _ at hc
  change b none + (∑ i ∈ A, b (some i)) ≤ _ at hb
  rw [Finset.sum_add_distrib] at hl
  omega

theorem lines (M : R.CircleMonomial Finset.univ t) : t ≤ 2 := by
  have := M.bound
  omega

theorem plane (i : Fin R.r) (M : R.CircleMonomial (Finset.univ.erase i) t) :
    t ≤ R.l i + 1 := by
  have h := M.bound
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ R.l j - 1) (Finset.mem_univ i)] at h
  have := R.degrees i
  omega

end CircleMonomial
end ClassicalFPP.SectionSix.IntegralDatum
