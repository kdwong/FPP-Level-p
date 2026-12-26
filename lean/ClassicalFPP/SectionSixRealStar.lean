import ClassicalFPP.SectionSixPlaneVolume
import ClassicalFPP.SectionSixHarmonicInclusion

/-! The middle Hodge relation on the real column of the tensor. -/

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

def firstStar (h : R.Mid) : Module.End ℂ (⋀[ℂ]^(m) R.SmallSpace) :=
  polarStar R.smallForm (R.full_degree h) (middleVolume (R.full_mid h)) (R.full_volume_ne h)

theorem firstStar_coordinate (h : R.Mid) (S : R.Subset) (x : ⋀[ℂ]^(m) R.SmallSpace) :
    (B).coord (R.firstIndex S) x =
      middleHodgeCoefficient (R.full_mid h) (R.firstIndex (complementaryColumn S h)) *
        (B).coord (R.firstIndex (complementaryColumn S h)) (R.firstStar h x) := by
  rw [← R.polar_coordinate, ← polarStar_apply R.smallForm (R.full_degree h)
    (middleVolume (R.full_mid h)) (R.full_volume_ne h), R.exchange_first h, volume_coordinate]
  rfl

def firstComponent : R.ColumnSpace R.odd.card →ₗ[ℂ] ⋀[ℂ]^(m) R.SmallSpace :=
  LinearMap.tensorComponent (R.furtherBasis.coord R.planeDiagram)

theorem remaining_coordinate (S : R.Subset) (w : R.ColumnSpace R.odd.card) :
    (b).coord S (R.remainingColumn w) =
      (B).coord (R.firstIndex S) (R.firstComponent w) := by
  have he : ((b).coord S).comp R.remainingColumn = ((B).coord (R.firstIndex S)).comp R.firstComponent := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, remainingColumn, R.realColumn_coord, firstComponent,
      LinearMap.tensorComponent_tmul, map_smul, Basis.coord_apply]
    change R.tableauBasis.repr (x ⊗ₜ[ℂ] y) (R.addPlanes S) = _
    rw [tableauBasis, Basis.repr_reindex_apply, Equiv.symm_symm, R.separate_planes, columnBasis,
      columnBasisOf, Basis.tensorProduct_repr_tmul_apply]
    rfl
  exact LinearMap.congr_fun he w

/-- The common eigenvalue of the first-column Hodge operator gives a
single Hodge sign for all vectors after the planes have been removed. -/
theorem real_hodge_eigenvalue (h : R.Mid) (c₀ : ℂ) :
    ∃ z : ℂ, ∀ w : R.ColumnSpace R.odd.card,
      (R.firstStar h).rTensor R.FurtherSpace w = c₀ • w →
      middleHodge h (R.remainingColumn w) = z • R.remainingColumn w := by
  obtain ⟨c, hc⟩ := R.volume_factor h
  refine ⟨c * (-1 : ℂ) ^ (R.odd.card * R.odd.card) * c₀, fun w hw ↦ ?_⟩
  have he : R.firstStar h (R.firstComponent w) = c₀ • R.firstComponent w := by
    have hh := congrArg R.firstComponent hw
    rw [map_smul, firstComponent, LinearMap.rTensor_def, LinearMap.tensorComponent_map,
      LinearMap.comp_id] at hh
    exact hh
  apply (b).repr.injective
  ext S
  let T := complementaryColumn S h
  have ht : S = complementaryColumn T h := (complementaryColumn_involutive h S).symm
  change (b).coord S _ = (b).coord S _
  rw [ht, middleHodge_coord h T, map_smul, smul_eq_mul, R.remaining_coordinate,
    R.remaining_coordinate, R.firstStar_coordinate h T, he, map_smul, smul_eq_mul, hc]
  rw [← middleHodgeCoefficient_complement_product h T]
  ring

end IntegralDatum
end ClassicalFPP.SectionSix
