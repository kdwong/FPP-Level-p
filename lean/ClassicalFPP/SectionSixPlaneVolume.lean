import ClassicalFPP.SectionSixOppositePlanes

/-! Comparison of oriented volumes before and after inserting the planes. -/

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

open private ClassicalFPP.exteriorPowerMap_coe from ClassicalFPP.ExteriorVolumeDuality

theorem exchange_lines : R.exchange.comp R.includeLines = R.includeLines := by
  apply (Pi.basisFun ℂ _).ext
  intro i
  rw [LinearMap.comp_apply, R.includeLines_basis, R.exchange_basis]
  rfl

local notation "E" => ExteriorAlgebra ℂ R.SmallSpace
local notation "F" => exteriorPower.map R.odd.card R.includeLines
local notation "M" => exteriorPower.map R.r R.exchange R.planes

theorem opposite_fill (y : R.AxisWedge) :
    (exteriorPower.map (m) R.exchange (R.fill _ y) : E) = ((F) y : E) * (M) := by
  have he : exteriorPower.map R.odd.card R.exchange ((F) y) = (F) y := by
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, R.exchange_lines]
  rw [ClassicalFPP.exteriorPowerMap_coe, fill, fillColumn_coe, map_mul,
    ← ClassicalFPP.exteriorPowerMap_coe, ← ClassicalFPP.exteriorPowerMap_coe, he]

theorem opposite_product (x y : R.AxisWedge) :
    (wedgeProduct (R.fill _ x) (exteriorPower.map (m) R.exchange (R.fill _ y)) : E) =
      (-1 : ℂ) ^ (R.r * R.odd.card) •
        ((exteriorPower.map _ R.includeLines (wedgeProduct x y) : E) *
          (R.planes : E) * (M)) := by
  rw [wedgeProduct_coe, R.opposite_fill, wedgeProduct_natural, wedgeProduct_coe,
    show (R.fill R.odd.card x : E) = ((F) x : E) * R.planes from rfl]
  rw [← mul_assoc, mul_assoc ((F) x : E) (R.planes : E),
    exteriorAlgebra_mul_swap R.planes ((F) y), mul_smul_comm, smul_mul_assoc, ← mul_assoc]

/-- Inserting the same plane vectors into each real exterior column
changes the volume pairing by a single scalar independent of the column. -/
theorem volume_factor (h : R.Mid) :
    ∃ c : ℂ, ∀ S : R.Subset, middleHodgeCoefficient (R.full_mid h) (R.firstIndex S) =
      c * middleHodgeCoefficient h S := by
  let L := (⋀[ℂ]^((m)+(m)) R.SmallSpace).subtype
  obtain ⟨p, hp⟩ := L.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _))
  let Ω := (middleVolume (R.full_mid h)).comp p
  have ho (x) : middleVolume (R.full_mid h) x = Ω (L x) := by
    exact congrArg (middleVolume (R.full_mid h)) (LinearMap.congr_fun hp x).symm
  let z := axisExteriorBasis _ (topColumn h)
  refine ⟨Ω ((-1 : ℂ) ^ (R.r * R.odd.card) •
    ((exteriorPower.map _ R.includeLines z : E) * R.planes * (M))), fun S ↦ ?_⟩
  let T := complementaryColumn S h
  have ht := R.exchange_first h T
  rw [show complementaryColumn T h = S from complementaryColumn_involutive h S] at ht
  unfold middleHodgeCoefficient
  rw [← ht, R.firstIndex_basis, R.firstIndex_basis, ho]
  change Ω (wedgeProduct (R.fill _ ((b) S))
    (exteriorPower.map (m) R.exchange (R.fill _ ((b) T))) : E) = _
  rw [R.opposite_product]
  conv_lhs =>
    arg 2
    rw [volume_top h (wedgeProduct ((b) S) ((b) T)), map_smul, SetLike.val_smul,
      smul_mul_assoc, smul_mul_assoc, smul_comm]
  rw [map_smul, smul_eq_mul, mul_comm]

end IntegralDatum
end ClassicalFPP.SectionSix
