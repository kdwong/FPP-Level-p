import ClassicalFPP.SectionSixExteriorDifferential
import ClassicalFPP.SectionSixTableauBasis

/-! The diagonal on the prescribed plane axes of the harmonic tensors. -/

noncomputable section
open Module TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix

variable {K C V W : Type} [Group K] [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {κ : K →* WithConv (C →ₐ[ℂ] ℂ)} {Y : AlgebraicGroupLieAlgebra ℂ C}

open Representation HasRegularDifferential

namespace IntegralDatum
attribute [local instance] axisOrder
variable {R : IntegralDatum} {D : Module.End ℂ R.SmallSpace}
  {a : Fin R.r → ℂ} {ρ : Representation ℂ K R.SmallSpace}

/-- Upper triangularity on the prescribed isotropic flag. -/
def PlaneFlag (D : Module.End ℂ R.SmallSpace) (a : Fin R.r → ℂ) : Prop :=
  ∀ i, D (R.isotropicBasis i) - a i • R.isotropicBasis i ∈
    Submodule.span ℂ (R.isotropicBasis '' {j | j < i})

theorem plane_trace (a : Fin R.r → ℂ) :
    (∑ i, a i) + (∑ j : R.Further, ∑ i ∈ R.rowsAt j.val, a i) =
      ∑ i, (R.l i : ℂ) * a i := by
  let g := fun j ↦ ∑ i ∈ R.rowsAt j, a i
  have he : (∑ j : R.Col, g j) = (∑ i, a i) +
      (∑ j : R.Further, ∑ i ∈ R.rowsAt j.val, a i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : R.Col)),
      Finset.sum_subtype (F := inferInstanceAs (Fintype R.Further)) _
        (show ∀ j : R.Col, j ∈ Finset.univ.erase (0 : R.Col) ↔ j ≠ 0 by simp)]
    simp only [g, rowsAt_zero]
  rw [← he]
  simp only [g, rowsAt, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let b : R.Col := ⟨R.l i, by have := R.degrees i; omega⟩
  have hb : Finset.univ.filter (fun j : R.Col ↦ j.val < R.l i) = Finset.Iio b := by
    ext j
    simp [b, Fin.lt_def]
  rw [← Finset.sum_filter, hb, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]

/-- The exterior power on each further column is a line in the
positive plane axes. Its diagonal is the sum over the rows it meets. -/
theorem PlaneFlag.further (h : PlaneFlag D a)
    (hd : ∀ x, HasRegularDifferential κ Y (fun k ↦ ρ k x) (D x)) (j : R.Further) :
    HasRegularDifferential κ Y (fun k ↦ columnAction ρ (R.columnHeight j.val) k
      (axisExteriorBasis (R.columnHeight j.val) (R.planeDiagram j)))
      ((∑ i ∈ R.rowsAt j.val, a i) • axisExteriorBasis (R.columnHeight j.val) (R.planeDiagram j)) := by
  let n := R.columnHeight j.val
  let S : Set.powersetCard (Fin R.r) n :=
    ⟨R.rowsAt j.val, by simp [n, columnHeight, j.property]⟩
  let e := Set.powersetCard.ofFinEmbEquiv.symm S
  have hm (i : Fin n) : e i ∈ R.rowsAt j.val := Finset.orderEmbOfFin_mem S.val S.prop i
  have he : Finset.univ.image e = R.rowsAt j.val := by
    simpa only [e, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
      Finset.image_orderEmbOfFin_univ S.val S.prop
  have hb : axisExteriorBasis n (R.planeDiagram j) =
      exteriorPower.ιMulti ℂ n (R.isotropicBasis ∘ e) := by
    have heq : R.plusAxis ∘ e = (R.planeDiagram j).val.orderEmbOfFin (R.planeDiagram j).prop :=
      Finset.orderEmbOfFin_unique _ (fun i ↦ Finset.mem_map.mpr ⟨e i, hm i, rfl⟩)
        (fun _ _ h ↦ R.plusAxis_increasing (e.strictMono h))
    unfold axisExteriorBasis
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      Set.powersetCard.ofFinEmbEquiv_symm_apply, ← heq]
    rfl
  have ha : (∑ i ∈ R.rowsAt j.val, a i) = ∑ i, a (e i) := by
    rw [← he, Finset.sum_image e.injective.injOn]
  rw [hb, ha]
  apply exterior_diagonal hd
  intro i
  apply (Submodule.span_mono _ : Submodule.span ℂ (R.isotropicBasis '' {k | k < e i}) ≤ _)
    (h (e i))
  rintro _ ⟨k, hk, rfl⟩
  change k < e i at hk
  have hmem : k ∈ Finset.univ.image e := by
    rw [he]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le
      (Finset.mem_filter.mp (hm i)).2 (R.ordered hk.le)⟩
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hmem
  exact ⟨l, fun h ↦ hk.ne (congrArg e h), rfl⟩

theorem PlaneFlag.further_planes (h : PlaneFlag D a)
    (hd : ∀ x, HasRegularDifferential κ Y (fun k ↦ ρ k x) (D x)) :
    HasRegularDifferential κ Y (fun k ↦ R.furtherAction ρ k R.furtherPlanes)
      ((∑ j : R.Further, ∑ i ∈ R.rowsAt j.val, a i) • R.furtherPlanes) := by
  rw [furtherPlanes, furtherBasis, furtherBasisOf, _root_.Basis.piTensorProduct_apply]
  exact many_weight (fun k j ↦ columnAction ρ (R.columnHeight j.val) k)
    (fun j : R.Further ↦ axisExteriorBasis (R.columnHeight j.val) (R.planeDiagram j))
    (fun j : R.Further ↦ ∑ i ∈ R.rowsAt j.val, a i) (h.further hd) (fun j ↦ by rw [map_one]; rfl)

end IntegralDatum
end ClassicalFPP.SectionSix
