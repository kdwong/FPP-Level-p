import SharedGK.Modules.Basic
import ClassicalFPP.GradingParabolic

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 140000

open LieAlgebra LieModule Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  (P : CartanPair A₀ g₀)



local notation "𝔤" => ℂ ⊗[ℝ] g₀
open private gradingStabilizerAmbientPair gradingRestriction gradingParabolicSubcomodule
  gradingLeviSubcomodule gradingRadicalSubcomodule gradingParabolicPair gradingLeviPair
  gradingRadicalModule from ClassicalFPP.GradingParabolic
variable (T : PositiveCartan (ℂ ⊗[ℝ] g₀))
variable (H : T.h)

include T H

local notation "K" => gradingStabilizerAmbientPair P (H : 𝔤)
local notation "q₀" => nonnegativeRootSubalgebra T.h H
local notation "l₀" => zeroRealRootSubalgebra T.h H

/-- The compact stabilizer and the projection along the positive
radical for a stable parabolic. Only stability of the parabolic
itself is used. The chosen Cartan need not be stable. -/
def parabolicOfStableGrading
    (hI : ∃ Y : P.kReal, (H : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀))
    (hreal : ∀ α : T.h.root, (α.1 H).im = 0)
    (hpos : ∀ α : T.h.root, T.rootBase.IsPos α → 0 ≤ (α.1 H).re)
    (hproper : q₀ ≠ ⊤)
    (hstable : ∀ x : 𝔤, P.theta.toLinearMap.baseChange ℂ x ∈ q₀ ↔ x ∈ q₀) :
    ProperThetaStableParabolic P (compactGradingStabilizer P H.val) where
  C := T
  grading := H
  imaginary_compact := hI
  grading_real := hreal
  adapted := hpos
  q := q₀
  l := l₀
  parabolic_space := nonnegativeRootSubalgebra_root_space T.h H
  levi_space := zeroRealRootSubalgebra_root_space T.h H
  proper := hproper
  theta_stable := hstable
  cartan_le_levi := cartan_le_zeroRealRootSubalgebra T.h H
  levi_le_parabolic := zeroRealRootSubalgebra_le_nonnegative T.h H
  projection := nonnegativeRootLeviProjection T.h H
  projection_levis := nonnegativeRootLeviProjection_left T.h H
  projection_kernel := nonnegativeRootLeviProjection_kernel T.h H
  restriction := gradingRestriction P H.val
  restriction_surjective := rationalStabilizerRestriction_surjective P.adjoint H.val
  restriction_kernel := rationalStabilizerRestriction_kernel P.adjoint H.val
  compactInclusion := coordinateTangentMap (gradingRestriction P H.val)
  compact_differential := coordinateTangentMap_functional (gradingRestriction P H.val)
  ambientPair := K
  parabolicPair := gradingParabolicPair P T H
  leviPair := gradingLeviPair P T H
  ambient_inclusion := rfl
  ambient_adjoint := rfl
  parabolic_inclusion := rfl
  levi_inclusion := rfl
  parabolic_adjoint := letI := (K).adjoint; (gradingParabolicSubcomodule P T H).subtype.map_coact
  levi_adjoint := letI := (K).adjoint; (gradingLeviSubcomodule P T H).subtype.map_coact
  radicalCoaction := letI := (K).adjoint; (gradingRadicalSubcomodule P T H).instComodule
  radical_adjoint := letI := (K).adjoint; (gradingRadicalSubcomodule P T H).subtype.map_coact
  radicalAction := LieModule.toEnd ℂ q₀ (gradingRadicalModule T H)
  radical_lie := fun _ _ ↦ rfl

end ClassicalFPP
