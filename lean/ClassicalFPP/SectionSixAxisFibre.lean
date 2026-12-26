import ClassicalFPP.SectionSixColumnChange
import ClassicalFPP.SectionSixHodge

/-! The prescribed sign character after the plane weights are fixed. -/

noncomputable section
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix.IntegralDatum
variable {R : IntegralDatum} {I : Finset (Fin R.f)}

abbrev AxisWedge (R : IntegralDatum) := ⋀[ℂ]^R.odd.card (Fin R.f → ℂ)

def Mid (R : IntegralDatum) := Fintype.card (Fin R.f) = 2 * R.odd.card

def HodgeSign (R : IntegralDatum) (z : ℂ) : Prop :=
  R.Mid → z ^ 2 = (-1 : ℂ) ^ (R.odd.card * R.odd.card)

/-- At middle height one takes the signed summand for the chosen
orientation. Hodge duality is on the remaining real axes. -/
def axisFibre (R : IntegralDatum) (z : ℂ) : Submodule ℂ R.AxisWedge :=
  if hm : R.Mid then
    axisCharacterSpace R.odd.card R.odd ⊓ (middleHodge hm).eigenspace z
  else axisCharacterSpace R.odd.card R.odd

theorem axisFibre_dimension (hf : 0 < R.f) {z : ℂ} (hz : R.HodgeSign z) :
    finrank ℂ (R.axisFibre z) = 1 := by
  let S : Set.powersetCard (Fin R.f) R.odd.card := ⟨R.odd, rfl⟩
  unfold axisFibre
  by_cases hm : R.Mid
  · rw [dif_pos hm]
    have hpos : 0 < R.odd.card := by unfold Mid at hm; rw [Fintype.card_fin] at hm; omega
    exact middle_signed_character_multiplicity_one hm hpos S z (hz hm)
  · rw [dif_neg hm]
    have hlt : 2 * R.odd.card < Fintype.card (Fin R.f) := by
      unfold Mid at hm
      have := R.odd_bound
      rw [Fintype.card_fin] at hm ⊢
      omega
    exact axisCharacterSpace_finrank_below_middle hlt S

namespace Column

variable (T : R.Column I)

def subset : Set.powersetCard (Fin R.f) R.odd.card := ⟨T.axes, T.axes_card⟩

def axisVector (z : ℂ) : R.AxisWedge :=
  if hm : R.Mid then middleSignedVector hm T.subset z
  else axisExteriorBasis R.odd.card T.subset

theorem axis_space :
    axisCharacterSpace R.odd.card T.subset.val = axisCharacterSpace R.odd.card R.odd := by
  change axisCharacterSpace R.odd.card T.axes = _
  rcases T.either with h | ⟨_, h⟩
  · rw [h]
  rw [h]
  ext x
  change (∀ s, axisExteriorRepresentation R.odd.card s x =
    axisCharacterScalar R.oddᶜ s • x) ↔
      (∀ s, axisExteriorRepresentation R.odd.card s x = axisCharacterScalar R.odd s • x)
  simp only [axisCharacterScalar, axisCharacter_compl]

theorem fibre_eq_span {z : ℂ} (hz : R.HodgeSign z) :
    R.axisFibre z = Submodule.span ℂ {T.axisVector z} := by
  unfold axisFibre axisVector
  rw [← T.axis_space]
  split
  next hm =>
    have hpos : 0 < R.odd.card := by
      have := T.i.isLt
      unfold Mid at hm
      rw [Fintype.card_fin] at hm
      omega
    exact middle_signed_character_space hm hpos T.subset z (hz hm)
  next hm =>
    have hlt : 2 * R.odd.card < Fintype.card (Fin R.f) := by
      unfold Mid at hm
      have := R.odd_bound
      rw [Fintype.card_fin] at hm ⊢
      omega
    exact axisCharacterSpace_eq_span_below_middle hlt T.subset

end Column
end ClassicalFPP.SectionSix.IntegralDatum
