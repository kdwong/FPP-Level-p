import ClassicalFPP.SectionFourTrivialPrescribedWallBlocks

noncomputable section

open scoped BigOperators

set_option autoImplicit false

namespace ClassicalFPP.SectionFour

variable {n m R j b : ℕ}
local notation "J" => Lemma47SplitBlock R j b

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin (n + 1))

private abbrev wallProductAxes : EnlargedCompactWeight.Coordinates R j b m ≃ Fin (n + 1) :=
  (lemma47ProductAxes (R := R) (j := j) (b := b) (m := m)).trans e

private theorem blockLabel_productAxis (u : EnlargedCompactWeight.Coordinates R j b m) :
    lemma47ProductBlockLabel e (wallProductAxes e u) =
      match u with
      | .inl (.inl i) => some (.inl i)
      | .inl (.inr i) => some (.inl i)
      | .inr (.inl (.inl i)) => some (.inr (.inl i))
      | .inr (.inl (.inr i)) => some (.inr (.inr i))
      | .inr (.inr _) => none := by
  rcases u with (u | u) | ((u | u) | u) <;>
    simp [wallProductAxes, Equiv.trans_apply, lemma47ProductAxes, lemma47ProductBlockLabel]

private theorem wall_original_trace_in_product_axes
    {Q : Type} [DecidableEq Q] (lab : Option J → Q) (active : Q) (A : ℤ) (k : Fin R → ℕ) :
    (∑ i, if lab (lemma47ProductBlockLabel e i) = active then
      (EnlargedCompactWeight.original (j := j) (b := b) (m := m) A k).row
        ((wallProductAxes e).symm i) else 0) =
    (∑ i : Fin R, if lab (some (.inl i)) = active then A else 0) +
    (∑ i : Fin R, if lab (some (.inl i)) = active then A - k i else 0) +
    ((∑ i : Fin j, if lab (some (.inr (.inl i))) = active then A else 0) +
      (∑ i : Fin b, if lab (some (.inr (.inr i))) = active then A - 1 else 0) +
      ∑ _ : Fin m, if lab none = active then A else 0) := by
  classical
  let f (i : Fin (n + 1)) : ℤ := if lab (lemma47ProductBlockLabel e i) = active then
    (EnlargedCompactWeight.original (j := j) (b := b) (m := m) A k).row
      ((wallProductAxes e).symm i) else 0
  calc
    (∑ i, f i) = ∑ u, f (wallProductAxes e u) := ((wallProductAxes e).sum_comp f).symm
    _ = _ := by
      simp only [f, Equiv.symm_apply_apply, EnlargedCompactWeight.Coordinates, Fintype.sum_sum_type,
        blockLabel_productAxis, EnlargedCompactWeight.row, EnlargedCompactWeight.original,
        Sum.elim_inl, Sum.elim_inr]

/-- The plane-and-line block contributes exactly the sum of its three
original highest-weight coordinates. -/
theorem prescribedPlaneLineWall_original_trace (p : Fin R) (q : Fin b) (A : ℤ) (k : Fin R → ℕ) :
    let a : J := .inl p
    let target : J := .inr (.inr q)
    let h : a ≠ target := Sum.inl_ne_inr
    let L := ComplementaryRootSignature.exchangeBlockMap a target h
    let active := some (⟨a,h⟩ : {i : J // i ≠ target})
    (∑ i, if L (lemma47ProductBlockLabel e i) = active then
      (EnlargedCompactWeight.original (j := j) (b := b) (m := m) A k).row
        ((wallProductAxes e).symm i) else 0) = 3 * A - k p - 1 := by
  classical
  intro a target hab L active
  rw [wall_original_trace_in_product_axes e L active A k]
  have hP (i : Fin R) : L (some (.inl i)) = active ↔ i = p := by
    change splitExchangeWallLabels a target hab (.inl i) = some ⟨a,hab⟩ ↔ i = p
    rw [splitExchangeWallLabels_eq_active]
    simp [a,target]
  have hL (i : Fin b) : L (some (.inr (.inr i))) = active ↔ i = q := by
    change splitExchangeWallLabels a target hab (.inr (.inr i)) = some ⟨a,hab⟩ ↔ i = q
    rw [splitExchangeWallLabels_eq_active]
    simp [a,target]
  have hS (i : Fin j) : L (some (.inr (.inl i))) ≠ active := by
    change splitExchangeWallLabels a target hab (.inr (.inl i)) ≠ some ⟨a,hab⟩
    rw [ne_eq, splitExchangeWallLabels_eq_active]
    simp [a,target]
  have hZ : L none ≠ active := by
    change (none : Option {i : J // i ≠ target}) ≠ some ⟨a, hab⟩
    intro h
    cases h
  simp only [hP, hL, hS, hZ, if_false, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] <;> ring

/-- The end block contributes the original residual determinant
coordinates and one original trivial line coordinate. -/
theorem prescribedEndWall_original_trace (q : Fin b) (A : ℤ) (k : Fin R → ℕ) :
    let L := ComplementaryRootSignature.endBlockMap (.inr (.inr q) : J)
    (∑ i, if L (lemma47ProductBlockLabel e i) = none then
      (EnlargedCompactWeight.original (j := j) (b := b) (m := m) A k).row
        ((wallProductAxes e).symm i) else 0) = (m + 1 : ℤ) * A - 1 := by
  classical
  intro L
  rw [wall_original_trace_in_product_axes e L none A k]
  have hP (i : Fin R) : L (some (.inl i)) ≠ none := by
    change splitEndWallLabels (.inr (.inr q) : J) (.inl i) ≠ none
    rw [ne_eq, splitEndWallLabels_eq_none]
    simp
  have hS (i : Fin j) : L (some (.inr (.inl i))) ≠ none := by
    change splitEndWallLabels (.inr (.inr q) : J) (.inr (.inl i)) ≠ none
    rw [ne_eq, splitEndWallLabels_eq_none]
    simp
  have hL (i : Fin b) : L (some (.inr (.inr i))) = none ↔ i = q := by
    change splitEndWallLabels (.inr (.inr q) : J) (.inr (.inr i)) = none ↔ i = q
    rw [splitEndWallLabels_eq_none]
    simp
  simp only [hP, hS, hL, if_false, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, show L none = none from rfl, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] <;> ring

end ClassicalFPP.SectionFour
