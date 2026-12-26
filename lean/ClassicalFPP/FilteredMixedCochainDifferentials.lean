import ClassicalFPP.FilteredMixedCochainMaps
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open TauCeti.Comodule WithConv
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option Elab.async false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.Comodule.tensor

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (X : GKModule.{u} Q.ambientPair)
  (hB : AlgebraicPointsSeparate B) (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (N).toSubmodule
local notation "E" => fun r ↦ ⋀[ℂ]^r T
local notation "D" => fun r ↦ Module.Dual ℂ (E r)
local notation "cD" => Q.transverseExteriorDualCoaction hB hC
local notation "cN" => Q.compactRadicalComodule hC hB
local notation "F" => fun r s ↦ Q.transverseExteriorDualSpectralSubcomodule hB hC r
  {z : ℂ | s ≤ z.re}
local notation "H" => Q.transverseExteriorDualHigherSubmodule hB hC
local notation "A" => Q.compactRadical_transverseExteriorDualAction
local notation "Act" => (X.action.comp (Q.u.incl.comp (N).incl)).toLinearMap
local notation "br" => (LieAlgebra.ad ℂ N).toLinearMap

local notation "Fs" => Q.filteredExteriorSubspace hB hC
local notation "Hs" => Q.filteredExteriorHigher hB hC
local notation "j" => Q.filteredMixedCoefficientInclusion X hB hC
local notation "q" => fun r s ↦ (Hs r s).mkQ.rTensor X.V
local notation "d" => Q.filteredMixedCoefficientAction X hB hC
local notation "I" => Q.filteredMixedCochainInclusion X hB hC
local notation "J" => Q.filteredMixedCochainQuotient X hB hC
local notation "δ" => Q.gradedNilradicalDifferential hB X hC

/-- Inclusion of the filtered term commutes with the differential on the
graded nilradical cochains. -/
theorem filteredMixedCochainInclusion_d (a r : ℕ) (s : ℝ)
    (f : Cochain N ((Fs r s) ⊗[ℂ] X.V) a) :
    I (a + 1) r s (differential (d r s) br a f) = δ a r (I a r s f) := by
  let ρ := (Q.compactRadicalCochainCoefficient X r).toLinearMap
  let g := differential (d r s) br a f
  have hIn : (j r s).compAlternatingMap f = I a r s f :=
    AlternatingMap.ext fun w ↦ (Q.filteredMixedCochainInclusion_apply X hB hC a r s f w).symm
  have hOut : I (a + 1) r s g = (j r s).compAlternatingMap g :=
    AlternatingMap.ext fun w ↦ Q.filteredMixedCochainInclusion_apply X hB hC (a + 1) r s g w
  calc
    _ = (j r s).compAlternatingMap g := hOut
    _ = differential ρ br a ((j r s).compAlternatingMap f) :=
      differential_postcompose (d r s) ρ br
        (fun x y ↦ (lie_skew y x).symm) (j r s)
        (Q.filteredMixedCoefficientInclusion_action X hB hC r s) a f
    _ = _ := congrArg (fun w ↦ differential ρ br a w) hIn

/-- The differential induced on the quotient of a transverse spectral
threshold uses the compact nilradical action on the ambient factor. -/
theorem filteredMixedCochainQuotient_d (a r : ℕ) (s : ℝ)
    (f : Cochain N ((Fs r s) ⊗[ℂ] X.V) a) :
    J (a + 1) r s (differential (d r s) br a f) =
      differential ((LinearMap.lTensorHom ((Fs r s) ⧸ (Hs r s))).comp Act) br a
        (J a r s f) := by
  let ρ := (LinearMap.lTensorHom ((Fs r s) ⧸ (Hs r s))).comp Act
  let g := differential (d r s) br a f
  have hIn : (q r s).compAlternatingMap f = J a r s f :=
    AlternatingMap.ext fun w ↦ (Q.filteredMixedCochainQuotient_apply X hB hC a r s f w).symm
  have hOut : J (a + 1) r s g = (q r s).compAlternatingMap g :=
    AlternatingMap.ext fun w ↦ Q.filteredMixedCochainQuotient_apply X hB hC (a + 1) r s g w
  calc
    _ = (q r s).compAlternatingMap g := hOut
    _ = differential ρ br a ((q r s).compAlternatingMap f) :=
      differential_postcompose (d r s) ρ br (fun x y ↦ (lie_skew y x).symm) (q r s)
        (fun x v ↦ LinearMap.congr_fun
          (Q.filteredMixedCoefficientQuotient_action X hB hC r s x) v) a f
    _ = _ := congrArg (fun w ↦ differential ρ br a w) hIn

end ClassicalFPP.ProperThetaStableParabolic
