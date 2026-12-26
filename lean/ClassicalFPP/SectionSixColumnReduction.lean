import ClassicalFPP.SectionSixAxisFibre
import ClassicalFPP.SectionSixHarmonicColumns

/-! Restriction to the real column after saturation of all plane weights. -/

noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem middleHodge_coord {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}
    (hm : Fintype.card I = 2 * n) (S : Set.powersetCard I n) (w : ⋀[ℂ]^n (I → ℂ)) :
    (axisExteriorBasis n).coord (complementaryColumn S hm) (middleHodge hm w) =
      middleHodgeCoefficient hm S * (axisExteriorBasis n).coord S w := by
  let b := axisExteriorBasis (I := I) n
  have h : (b.coord (complementaryColumn S hm)).comp (middleHodge hm) =
      middleHodgeCoefficient hm S • b.coord S := by
    apply b.ext
    intro T
    by_cases ht : T = S
    · subst T
      simp [b, middleHodge_basis, Basis.coord_apply]
    have hne : complementaryColumn T hm ≠ complementaryColumn S hm := fun he ↦
      ht (by simpa only [complementaryColumn_involutive] using
        congrArg (fun U ↦ complementaryColumn U hm) he)
    simp [b, middleHodge_basis, Basis.coord_apply, ht, hne]
  exact LinearMap.congr_fun h w

namespace IntegralDatum
variable (R : IntegralDatum)

abbrev Subset := Set.powersetCard (Fin R.f) R.odd.card

/-- Insert the fixed plane vectors in each exterior column. -/
def addPlanes (S : R.Subset) : R.Tableau := fun j ↦
  if hj : j = 0 then
    ⟨R.planeAxes j ∪ S.val.map R.realAxis, by
      have hd : Disjoint (R.planeAxes j) (S.val.map R.realAxis) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨k, _, he⟩ := Finset.mem_map.mp hy
        exact Sum.inr_ne_inl he
      change (_ ∪ _ : Finset _).card = R.columnHeight j
      rw [Finset.card_union_of_disjoint hd, Finset.card_map, columnHeight, if_pos hj,
        show S.val.card = R.odd.card from S.prop, planeAxes, Finset.card_map]⟩
  else
    ⟨R.planeAxes j, by
      change (R.planeAxes j).card = R.columnHeight j
      simp [planeAxes, columnHeight, hj]⟩

theorem addPlanes_recovers {T : R.Tableau} (hT : T.Prescribed) :
    R.addPlanes ⟨T.realSubset, T.realSubset_card hT⟩ = T := by
  funext j
  apply Subtype.ext
  by_cases hj : j = 0
  · subst j
    rw [T.first_column hT]
    simp [addPlanes]
  rw [T.other_columns hT hj]
  simp [addPlanes, hj]

/-- The remaining exterior tensor with its actual ordered basis. -/
def realColumn : (R.Tableau → ℂ) →ₗ[ℂ] R.AxisWedge :=
  (axisExteriorBasis (I := Fin R.f) R.odd.card).equivFun.symm.toLinearMap.comp
    (LinearMap.funLeft ℂ ℂ R.addPlanes)

theorem realColumn_coord (f : R.Tableau → ℂ) (S : R.Subset) :
    (axisExteriorBasis R.odd.card).coord S (R.realColumn f) = f (R.addPlanes S) := by
  let b := axisExteriorBasis (I := Fin R.f) R.odd.card
  exact congrFun (b.equivFun.apply_symm_apply (fun S ↦ f (R.addPlanes S))) S

/-- The component condition and the signed Hodge relation, written in
the orthogonal basis, identify the real-axis fibre after restriction. -/
theorem realColumn_mem {f : R.Tableau → ℂ} {z : ℂ}
    (hs : ∀ (S : R.Subset) (s : evenAxisSigns (Fin R.f)),
      axisCharacterScalar S.val s * f (R.addPlanes S) =
        axisCharacterScalar R.odd s * f (R.addPlanes S))
    (hh : ∀ (hm : R.Mid) (S : R.Subset),
      middleHodgeCoefficient hm S * f (R.addPlanes S) =
        z * f (R.addPlanes (complementaryColumn S hm))) :
    R.realColumn f ∈ R.axisFibre z := by
  let b := axisExteriorBasis (I := Fin R.f) R.odd.card
  have he : R.realColumn f ∈ axisCharacterSpace R.odd.card R.odd := by
    intro s
    apply b.equivFun.injective
    funext S
    change b.coord S _ = b.coord S _
    rw [axisExterior_coord_action, map_smul, smul_eq_mul,
      R.realColumn_coord, hs]
  unfold axisFibre
  split
  next hm =>
    refine ⟨he, Module.End.mem_eigenspace_iff.mpr ?_⟩
    apply b.equivFun.injective
    funext S
    let U := complementaryColumn S hm
    have hu : complementaryColumn U hm = S := complementaryColumn_involutive hm S
    change b.coord S _ = b.coord S _
    rw [← hu, middleHodge_coord, map_smul, smul_eq_mul,
      R.realColumn_coord, R.realColumn_coord, hh]
  exact he

end IntegralDatum
end ClassicalFPP.SectionSix
