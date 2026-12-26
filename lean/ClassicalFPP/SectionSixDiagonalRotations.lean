import ClassicalFPP.SectionSixDiagonalColumns

/-! Plane rotations and real signs on the tensor of exterior columns. -/

noncomputable section
open Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

open Representation
namespace IntegralDatum
variable {R : IntegralDatum} {n : ℕ} {K : Type} [Group K]

/-- On an isotropic pair the two eigenvalues are reciprocal.
The orthogonal complement is fixed. -/
def rotationEntry (u : ℂ) (p q a : R.Axis) : ℂ :=
  (if a = p then u else 1) / (if a = q then u else 1)

abbrev rotationScalar (p q a : R.Axis) := rotationEntry 2 p q a

def countAxis (T : R.ColumnIndex n) (a : R.Axis) :=
  (Finset.univ.filter fun j ↦ a ∈ cells T j).card

def columnWeight (T : R.ColumnIndex n) (p q : R.Axis) : ℤ :=
  (countAxis T p : ℤ) - countAxis T q

theorem weight_separate (T : R.Tableau) (i : Fin R.r) :
    columnWeight (R.separate T) (R.plusAxis i) (R.minusAxis i) = T.planeWeight i := by
  simp only [columnWeight, countAxis, cells_separate, Tableau.planeWeight, Tableau.occurrences]

private theorem product_hits (u : ℂ) (T : R.ColumnIndex n) (p : R.Axis) :
    (∏ j, ∏ a ∈ cells T j, (if a = p then u else 1 : ℂ)) = u ^ countAxis T p := by
  simp only [Finset.prod_ite_eq' _ p (fun _ ↦ u)]
  rw [← Finset.prod_filter]
  simp [countAxis]

theorem product_rotations {u : ℂ} (hu : u ≠ 0) (T : R.ColumnIndex n) (p q : R.Axis) :
    (∏ j, ∏ a ∈ cells T j, rotationEntry u p q a) = u ^ columnWeight T p q := by
  simp only [rotationEntry, Finset.prod_div_distrib, product_hits,
    columnWeight, zpow_sub₀ hu, zpow_natCast]

theorem column_eigenvalue (ρ : Representation ℂ K R.SmallSpace)
    (b : Basis R.Axis ℂ R.SmallSpace) (k : K) (p q : R.Axis)
    {u : ℂ} (hu : u ≠ 0) (h : ∀ a, ρ k (b a) = rotationEntry u p q a • b a) (T : R.ColumnIndex n) :
    R.columnRepresentation ρ n k (R.columnBasisOf b n T) =
      u ^ columnWeight T p q • R.columnBasisOf b n T := by
  rw [diagonal_columns ρ b k _ h, product_rotations hu]

theorem tableau_eigenvalue (ρ : Representation ℂ K R.SmallSpace) (k : K) (i : Fin R.r)
    (h : ∀ a, ρ k (Pi.basisFun ℂ _ a) =
      rotationScalar (R.plusAxis i) (R.minusAxis i) a • Pi.basisFun ℂ _ a) (T : R.Tableau) :
    R.columnRepresentation ρ R.odd.card k (R.tableauBasis T) =
      (2 : ℂ) ^ T.planeWeight i • R.tableauBasis T := by
  rw [tableauBasis, Basis.reindex_apply, Equiv.symm_symm, columnBasis,
    column_eigenvalue ρ _ k _ _ (by norm_num : (2 : ℂ) ≠ 0) h, weight_separate]

/-- A simultaneous sign reversal on the real lines fixes the isotropic
plane vectors. -/
def signScalar (s : evenAxisSigns (Fin R.f)) : R.Axis → ℂ
  | .inl _ => 1
  | .inr i => (s.val i : ℤ)

def tableauSign (s : evenAxisSigns (Fin R.f)) (T : R.Tableau) : ℂ :=
  ∏ j, ∏ a ∈ (T j).val, signScalar s a

theorem tableau_sign (ρ : Representation ℂ K R.SmallSpace) (k : K)
    (s : evenAxisSigns (Fin R.f)) (h : ∀ a, ρ k (Pi.basisFun ℂ _ a) =
      signScalar s a • Pi.basisFun ℂ _ a) (T : R.Tableau) :
    R.columnRepresentation ρ R.odd.card k (R.tableauBasis T) =
      tableauSign s T • R.tableauBasis T := by
  rw [tableauBasis, Basis.reindex_apply, Equiv.symm_symm, columnBasis,
    diagonal_columns ρ _ k _ h]
  simp only [cells_separate, tableauSign]

theorem tableauSign_planes (s : evenAxisSigns (Fin R.f)) (S : R.Subset) :
    tableauSign s (R.addPlanes S) = axisCharacterScalar S.val s := by
  have he (j) : (∏ a ∈ R.planeAxes j, signScalar s a) = 1 := by
    rw [planeAxes, Finset.prod_map]
    exact Finset.prod_eq_one fun _ _ ↦ rfl
  have hd : Disjoint (R.planeAxes 0) (S.val.map R.realAxis) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, hh⟩ := Finset.mem_map.mp hy
    exact Sum.inr_ne_inl hh
  unfold tableauSign
  rw [Finset.prod_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rw [show (R.addPlanes S 0).val = R.planeAxes 0 ∪ S.val.map R.realAxis by simp [addPlanes],
      Finset.prod_union hd, he, one_mul, Finset.prod_map]
    let φ : ℤˣ →* ℂ := (Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)
    exact (map_prod φ s.val S.val).symm
  · intro j _ hj
    simpa only [addPlanes, dif_neg hj] using he j

end IntegralDatum
end ClassicalFPP.SectionSix
