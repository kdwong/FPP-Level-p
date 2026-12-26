import ClassicalFPP.SectionSixVolumeCoordinate

/-! The complementary column with the opposite plane orientations. -/

noncomputable section
open Module Representation
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

open Set Set.powersetCard

namespace IntegralDatum
variable (R : IntegralDatum)
attribute [local instance] IntegralDatum.axisOrder

local notation "m" => R.r + R.odd.card
local notation "B" => axisExteriorBasis (I := R.Axis) (m)
local notation "b" => axisExteriorBasis (I := Fin R.f) R.odd.card

theorem full_mid (h : R.Mid) : Fintype.card R.Axis = 2 * (m) := by
  unfold Mid at h
  simp only [Axis, Fintype.card_sum, Fintype.card_fin] at h ⊢
  omega

theorem full_degree (h : R.Mid) : finrank ℂ R.SmallSpace = (m) + (m) := by
  change finrank ℂ (R.Axis → ℂ) = _
  rw [finrank_fintype_fun_eq_card, R.full_mid h, two_mul]

theorem full_volume_ne (h : R.Mid) : middleVolume (R.full_mid h) ≠ 0 := by
  intro he
  have hz := LinearMap.congr_fun he (axisExteriorBasis _ (topColumn (R.full_mid h)))
  simp [middleVolume, Basis.coord_apply] at hz

theorem first_mem (S : R.Subset) (i : R.Axis) :
    i ∈ (R.firstIndex S).val ↔
      (∃ j, i = R.plusAxis j) ∨ ∃ j ∈ S.val, i = R.realAxis j := by
  simp [firstIndex, planeAxes, rowsAt_zero, Finset.mem_map, eq_comm]

private theorem plus_eq (i : Fin R.r) : R.plusAxis i = .inl (.inl i) := rfl
private theorem minus_eq (i : Fin R.r) : R.minusAxis i = .inl (.inr i) := rfl
private theorem real_eq (i : Fin R.f) : R.realAxis i = .inr i := rfl

theorem dual_mem (h : R.Mid) (S : R.Subset) {i : R.Axis} (hi : i ∈ (R.firstIndex S).val) :
    R.dualAxis i ∈ (complementaryColumn (R.firstIndex (complementaryColumn S h))
      (R.full_mid h)).val := by
  simp only [complementaryColumn, Finset.mem_compl]
  rw [R.first_mem]
  rcases (R.first_mem S i).mp hi with ⟨j, rfl⟩ | ⟨j, hj, rfl⟩
  · simp [plus_eq, minus_eq, real_eq, dualAxis]
  simp [plus_eq, real_eq, dualAxis, hj]

theorem dual_ordered (S : R.Subset) {i j : R.Axis}
    (hi : i ∈ (R.firstIndex S).val) (hj : j ∈ (R.firstIndex S).val) (hij : @LT.lt R.Axis R.axisOrder.toLT i j) :
    @LT.lt R.Axis R.axisOrder.toLT (R.dualAxis i) (R.dualAxis j) := by
  change R.axisNumber i < R.axisNumber j at hij
  change R.axisNumber (R.dualAxis i) < R.axisNumber (R.dualAxis j)
  rcases (R.first_mem S i).mp hi with ⟨a, rfl⟩ | ⟨a, _, rfl⟩ <;>
    rcases (R.first_mem S j).mp hj with ⟨c, rfl⟩ | ⟨c, _, rfl⟩ <;>
      simp [axisNumber, dualAxis, plus_eq, minus_eq, real_eq] at hij ⊢ <;> omega

/-- The order of the real axes followed by the plane vectors is
unchanged on passing from positive to negative plane vectors. -/
theorem exchange_first (h : R.Mid) (S : R.Subset) :
    exteriorPower.map (m) R.exchange ((B) (R.firstIndex S)) =
      (B) (complementaryColumn (R.firstIndex (complementaryColumn S h)) (R.full_mid h)) := by
  let T := R.firstIndex S
  let U := complementaryColumn (R.firstIndex (complementaryColumn S h)) (R.full_mid h)
  let e := ofFinEmbEquiv.symm T
  have he (i) : e i ∈ T.val := Finset.orderEmbOfFin_mem T.val T.prop i
  have h₁ (i) : (R.dualAxis ∘ e) i ∈ U.val := R.dual_mem h S (he i)
  have h₂ : @StrictMono _ _ _ R.axisOrder.toPreorder (R.dualAxis ∘ e) := fun i j h ↦
    R.dual_ordered S (he i) (he j) (@OrderEmbedding.strictMono _ _ _ R.axisOrder.toPreorder e i j h)
  have h₃ := Finset.orderEmbOfFin_unique U.prop h₁ h₂
  change exteriorPower.map (m) R.exchange ((B) T) = (B) U
  rw [axisExteriorBasis, exteriorPower.basis_apply, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
  apply congrArg (exteriorPower.ιMulti ℂ (m))
  funext i
  have hh : R.dualAxis (e i) = ofFinEmbEquiv.symm U i := congrFun h₃ i
  exact (R.exchange_basis (e i)).trans (congrArg (Pi.basisFun ℂ R.Axis) hh)

end IntegralDatum
end ClassicalFPP.SectionSix
