import SharedGK.Modules.Basic
import ClassicalFPP.NestedParabolicDeterminants
import ClassicalFPP.NestedRightInductionTopDegree
import ClassicalFPP.ParabolicRhoTrace
import ClassicalFPP.ParabolicRhoShift

/-! The relative determinant contributes twice the difference
of the two nilradical half-sums on the common Cartan subalgebra. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.BottomLayerCartan

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

open SectionFour
attribute [local instance] LieRing.ofAssociativeRing

variable (a : C.Weight) (ha : C.Dominant (fun _ ↦ True) a)
  (h : C.ContainsLambdaAParabolic a)

local notation "hNZ" => C.ne_zero_of_containsLambdaAParabolic a h
local notation "hc" => C.projectedParameterCompactStabilizer_connected a
local notation "hp" => C.projectedParameterCompactStabilizer_pointsSeparate_of_connected a hc
local notation "Q₁" => C.projectedParameterParabolic a ha hNZ
local notation "N" => C.projectedNestedParabolic a ha hNZ h hp hc
local notation "R" => (N).relative
local notation "C₁" => C.projectedParameterBottomLayerCartan a ha hNZ hp hc
local notation "Wgt" => Module.Dual ℂ Q.C.h

private theorem determinantTrace_on_cartan (x : Q.C.h) :
    Q.determinantTrace (LieSubalgebra.inclusion Q.cartan_le_levi x) = 2 * Q.rhoU x := by
  rw [← Q.leviRhoUCharacter_restrict]
  change _ = 2 * ((1 / 2 : ℂ) * Q.determinantTrace (LieSubalgebra.inclusion Q.cartan_le_levi x))
  rw [← mul_assoc,show (2 : ℂ) * (1 / 2) = 1 by norm_num,one_mul]

/-- The full Cartan restriction of the relative determinant. -/
def relativeDeterminantWeight : Wgt :=
  ((R).determinant.differential.comp (N).relativeLeviInParabolic).toLinearMap.comp
    (LieSubalgebra.inclusion (Q₁).cartan_le_levi).toLinearMap

theorem relativeDeterminantWeight_eq :
    C.relativeDeterminantWeight a ha h = (2 : ℕ) • (@Sub.sub (Wgt) inferInstance (Q₁).rhoU Q.rhoU) := by
  apply LinearMap.ext
  intro x
  have ht := (C.projectedNestedParabolic_determinants a ha hNZ h).2
    (LieSubalgebra.inclusion (Q₁).cartan_le_levi x)
  change (Q₁).determinantTrace (LieSubalgebra.inclusion (Q₁).cartan_le_levi x) =
    Q.determinantTrace (LieSubalgebra.inclusion Q.cartan_le_levi x) +
      C.relativeDeterminantWeight a ha h x at ht
  have he : 2 * (Q₁).rhoU x = 2 * Q.rhoU x + C.relativeDeterminantWeight a ha h x :=
    (determinantTrace_on_cartan (Q := Q₁) x).symm.trans
      (ht.trans (congrArg (fun z ↦ z + C.relativeDeterminantWeight a ha h x)
        (determinantTrace_on_cartan (Q := Q) x)))
  have hlin (v w c : ℂ) (he : 2 * v = 2 * w + c) : c = (v - w) + (v - w) := by
    linear_combination -he
  rw [two_smul]
  exact hlin ((Q₁).rhoU x) (Q.rhoU x) (C.relativeDeterminantWeight a ha h x) he

theorem relativeNormalizedWeight (lam : Wgt) :
    (@Add.add (Wgt) inferInstance (lam + C.relativeDeterminantWeight a ha h) (Q₁).rhoL) - Q.rhoL =
      (@Add.add (Wgt) inferInstance lam (Q₁).rhoU) - Q.rhoU := by
  let u₁ : Wgt := (Q₁).rhoU
  let u₂ : Wgt := Q.rhoU
  let l₁ : Wgt := (Q₁).rhoL
  let l₂ : Wgt := Q.rhoL
  have hρ : l₁ + u₁ = l₂ + u₂ :=
    (Q₁).rho_eq_rhoL_add_rhoU.symm.trans Q.rho_eq_rhoL_add_rhoU
  have hl : l₁ = l₂ + u₂ - u₁ := eq_sub_iff_add_eq.mpr hρ
  rw [C.relativeDeterminantWeight_eq a ha h]
  change lam + 2 • (u₁ - u₂) + l₁ - l₂ = lam + u₁ - u₂
  rw [hl,two_smul]
  abel

end ClassicalFPP.BottomLayerCartan
