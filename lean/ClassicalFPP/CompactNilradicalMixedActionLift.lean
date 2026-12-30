import ClassicalFPP.CompactNilradicalMixedCoefficientFiltration
import ClassicalFPP.CoefficientActionLift
import Mathlib.RingTheory.Flat.Basic

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (X : Representations.{u} Q.ambientPair)

local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (N).toSubmodule
local notation "E" => fun r ↦ ⋀[ℂ]^r T
local notation "W" => fun r ↦ Module.Dual ℂ (E r)
local notation "A" => Q.compactRadical_transverseExteriorDualAction
local notation "F" => fun r ↦ dualTensorHomEquiv ℂ (E r) X.V

private local instance exteriorFinite (r : ℕ) : FiniteDimensional ℂ (E r) :=
  Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower r)

variable (hB : AlgebraicPointsSeparate B) (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

local notation "cD" => Q.transverseExteriorDualCoaction hB hC
local notation "S" => fun r s ↦ Q.transverseExteriorDualSpectralSubcomodule hB hC r
  {z : ℂ | s ≤ z.re}
local notation "H" => Q.transverseExteriorDualHigherSubmodule hB hC

/-- The linear action on a transverse threshold simultaneously intertwines
the mixed coefficient inclusion and the quotient by higher degrees. -/
def compactRadicalCochainCoefficientActionLift (r : ℕ) (s : ℝ) :
    let _ := cD r
    let _ := (S r s).instComodule
    let j := (F r).toLinearMap.comp ((S r s).carrier.subtype.rTensor X.V)
    let q := (H r s).carrier.mkQ.rTensor X.V
    CoefficientActionLift j q (Q.compactRadicalCochainCoefficient X r).toLinearMap
      (fun x : N ↦ (X.action (Q.u.incl x)).lTensor ((S r s) ⧸ (H r s).carrier)) := by
  let _ := cD r
  let _ := (S r s).instComodule
  let j := (F r).toLinearMap.comp ((S r s).carrier.subtype.rTensor X.V)
  let q := (H r s).carrier.mkQ.rTensor X.V
  have hj : Function.Injective j :=
    (F r).injective.comp
      (Module.Flat.rTensor_preserves_injective_linearMap (M := X.V)
        (S r s).carrier.subtype (S r s).carrier.subtype_injective)
  exact CoefficientActionLift.ofPointwise j q (Q.compactRadicalCochainCoefficient X r).toLinearMap
    _ hj (fun x ↦ Q.compactRadicalCochainCoefficient_filtration_action X hB hC r s x)

end ClassicalFPP.ProperThetaStableParabolic
