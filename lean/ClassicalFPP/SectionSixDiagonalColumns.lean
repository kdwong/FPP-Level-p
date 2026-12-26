import ClassicalFPP.SectionSixTableauBasis

/-! Weights of the full tensor of exterior powers. -/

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
variable {ι V K : Type} [LinearOrder ι] [Group K] [AddCommGroup V] [Module ℂ V]

/-- The weight of a single exterior monomial is the product of the
weights of its axes. -/
theorem diagonal_exterior (ρ : Representation ℂ K V) (b : Basis ι ℂ V) (k : K)
    (d : ι → ℂ) (h : ∀ a, ρ k (b a) = d a • b a)
    {n : ℕ} (S : Set.powersetCard ι n) :
    columnAction ρ n k (b.exteriorPower n S) =
      (∏ a ∈ S.val, d a) • b.exteriorPower n S := by
  let e := Set.powersetCard.ofFinEmbEquiv.symm S
  have hi : Finset.univ.image e = S.val := by
    simpa only [e, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
      Finset.image_orderEmbOfFin_univ S.val S.prop
  have hp : ∏ j, d (e j) = ∏ a ∈ S.val, d a := by
    rw [← Finset.prod_image e.injective.injOn, hi]
  rw [exteriorPower.basis_apply]
  change exteriorPower.map n (ρ k) (exteriorPower.ιMulti ℂ n (b ∘ e)) =
    _ • exteriorPower.ιMulti ℂ n (b ∘ e)
  have he : ρ k ∘ (b ∘ e) = fun j ↦ d (e j) • (b ∘ e) j := funext fun j ↦ h _
  rw [exteriorPower.map_apply_ιMulti, he, AlternatingMap.map_smul_univ, hp]

namespace IntegralDatum
attribute [local instance] axisOrder
variable {R : IntegralDatum} {n : ℕ}

/-- Read the actual index of each exterior factor, allowing the first
column to have changed height. -/
def cells (T : R.ColumnIndex n) (j : R.Col) : Finset R.Axis :=
  if h : j = 0 then T.1.val else (T.2 ⟨j, h⟩).val

@[simp] theorem cells_first (T : R.ColumnIndex n) : cells T 0 = T.1.val := by simp [cells]

theorem cells_further (T : R.ColumnIndex n) (j : R.Further) :
    cells T j.val = (T.2 j).val := by simp [cells, j.property]

@[simp] theorem cells_separate (T : R.Tableau) (j : R.Col) :
    cells (R.separate T) j = (T j).val := by
  by_cases hj : j = 0
  · subst j
    exact (cells_first _).trans (R.separate_first T)
  exact cells_further _ ⟨j, hj⟩

theorem cells_size (T : R.ColumnIndex n) (j : R.Col) (hj : j ≠ 0) :
    (cells T j).card = (R.rowsAt j).card := by
  have h : (T.2 ⟨j, hj⟩).val.card = R.columnHeight j := (T.2 ⟨j, hj⟩).prop
  simp only [cells, dif_neg hj, h, columnHeight, if_neg hj, add_zero]

variable (ρ : Representation ℂ K R.SmallSpace) (b : Basis R.Axis ℂ R.SmallSpace)
  (k : K) (d : R.Axis → ℂ) (h : ∀ a, ρ k (b a) = d a • b a)

include h in
theorem diagonal_further (T : R.FurtherIndex) :
    R.furtherAction ρ k (R.furtherBasisOf b T) =
      (∏ j : R.Further, ∏ a ∈ (T j).val, d a) • R.furtherBasisOf b T := by
  rw [furtherBasisOf, _root_.Basis.piTensorProduct_apply]
  let v := fun j : R.Further ↦ b.exteriorPower (R.columnHeight j.val) (T j)
  let w := fun j : R.Further ↦ ∏ a ∈ (T j).val, d a
  let g := fun j : R.Further ↦ columnAction ρ (R.columnHeight j.val) k
  change PiTensorProduct.map g (PiTensorProduct.tprod ℂ v) = _ • PiTensorProduct.tprod ℂ v
  have he : (fun j ↦ g j (v j)) = fun j ↦ w j • v j :=
    funext fun j ↦ diagonal_exterior ρ b k d h (T j)
  rw [PiTensorProduct.map_tprod, he, MultilinearMap.map_smul_univ]

include h in
/-- Simultaneous diagonal action on all columns. -/
theorem diagonal_columns (T : R.ColumnIndex n) :
    R.columnRepresentation ρ n k (R.columnBasisOf b n T) =
      (∏ j, ∏ a ∈ cells T j, d a) • R.columnBasisOf b n T := by
  obtain ⟨S, U⟩ := T
  let T : R.ColumnIndex n := (S, U)
  let f := fun j ↦ ∏ a ∈ cells T j, d a
  have h₀ : (∏ j, f j) = (∏ a ∈ S.val, d a) * ∏ j : R.Further, ∏ a ∈ (U j).val, d a := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : R.Col)),
      Finset.prod_subtype (F := inferInstanceAs (Fintype R.Further)) _ (show ∀ j : R.Col, j ∈ Finset.univ.erase (0 : R.Col) ↔ j ≠ 0 by simp)]
    simp only [f, cells_first, cells_further, T]
  rw [columnBasisOf, Basis.tensorProduct_apply, columnRepresentation,
    Representation.tprod_apply, TensorProduct.map_tmul, diagonal_exterior ρ b k d h,
    diagonal_further ρ b k d h, TensorProduct.smul_tmul_smul, ← h₀]

end IntegralDatum
end ClassicalFPP.SectionSix
