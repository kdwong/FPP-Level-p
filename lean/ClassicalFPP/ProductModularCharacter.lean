import ClassicalFPP.RetainedHalfModularCharacter

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Langlands.RealCoveringGroups

namespace ClassicalFPP.NormalizedParabolic

variable {G H : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H]

theorem modularCharacter_prod (g : G) (h : H) :
    Measure.modularCharacter (g,h) = Measure.modularCharacter g * Measure.modularCharacter h := by
  borelize G H
  let μ : Measure G := Measure.haar
  let ν : Measure H := Measure.haar
  have hm : Measure.map (· * (g,h)) (μ.prod ν) =
      (Measure.modularCharacterFun g * Measure.modularCharacterFun h) • (μ.prod ν) := by
    change Measure.map (Prod.map (· * g) (· * h)) (μ.prod ν) = _
    rw [← Measure.map_prod_map μ ν (measurable_mul_const g) (measurable_mul_const h),
      Measure.map_right_mul_eq_modularCharacterFun_smul,
      Measure.map_right_mul_eq_modularCharacterFun_smul,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  change Measure.modularCharacterFun (g,h) =
    Measure.modularCharacterFun g * Measure.modularCharacterFun h
  rw [Measure.modularCharacterFun_eq_haarScalarFactor (μ.prod ν)]
  simp only [hm,
    Measure.haarScalarFactor_smul, Measure.haarScalarFactor_self, smul_eq_mul, mul_one]

theorem halfModularCharacter_prod (g : G) (h : H) :
    (halfModularCharacter (g,h) : ℂˣ) = halfModularCharacter g * halfModularCharacter h := by
  apply Units.ext
  simp only [Units.val_mul, halfModularCharacter_coe]
  rw [modularCharacter_prod, NNReal.coe_mul,
    Real.sqrt_mul (NNReal.coe_nonneg _), Complex.ofReal_mul]

end ClassicalFPP.NormalizedParabolic
