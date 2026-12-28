import ClassicalFPP.NegativeRoot
import ClassicalFPP.RationalVectorStabilizerHopf
import ClassicalFPP.RationalStabilizerTangent
import ClassicalFPP.FixedCartanRootSubcomodule
import ClassicalFPP.RootGradedLeviRootSpaces
import ClassicalFPP.RootGradingTransportComplex
import ClassicalFPP.CartanCompactKillingForm
import ClassicalFPP.WeaklyGoodRealization

/-! The parabolic and the compact Levi determined by a compact grading. -/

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

abbrev compactGradingStabilizer (H : 𝔤) :=
  rationalStabilizerCoordinate P.adjoint H

private abbrev gradingRestriction (H : 𝔤) :=
  rationalStabilizerRestriction P.adjoint H

private def gradingStabilizerAmbientPair (H : 𝔤) :
    GKCoordinates (compactGradingStabilizer P H) 𝔤 where
  inclusion := P.inclusion.comp (coordinateTangentMap (gradingRestriction P H))
  adjoint := letI := P.adjoint; Corestrict (M := 𝔤) (gradingRestriction P H).toCoalgHom

private def gradingStabilizerCompactRestriction (H : 𝔤) :
    GKCoordinates.CompactRestriction P.pairCoordinates (gradingStabilizerAmbientPair P H) where
  coordinate := gradingRestriction P H
  tangent := coordinateTangentMap (gradingRestriction P H)
  inclusion_eq := rfl
  tangent_eq D := (coordinateTangentMap_functional (gradingRestriction P H) D).symm
  adjoint_eq := rfl

private theorem gradingStabilizer_fixes (H : 𝔤) :
    (gradingStabilizerAmbientPair P H).adjoint.coact H =
      H ⊗ₜ[ℂ] (1 : compactGradingStabilizer P H) :=
  rationalStabilizerRestriction_fixes P.adjoint H

variable (T : PositiveCartan (ℂ ⊗[ℝ] g₀))
variable (H : T.h)

include T H

private local instance gradingCoordinateFlat :
    Module.Flat ℂ (compactGradingStabilizer P (H : 𝔤)) := by
  letI : Module.Free ℂ (compactGradingStabilizer P (H : 𝔤)) := Module.Free.of_divisionRing ℂ _
  exact Module.Flat.of_free

local notation "K" => gradingStabilizerAmbientPair P (H : 𝔤)
local notation "r" => gradingStabilizerCompactRestriction P (H : 𝔤)
local notation "q₀" => nonnegativeRootSubalgebra T.h H
local notation "l₀" => zeroRealRootSubalgebra T.h H
local notation "n" => positiveRootSubalgebra T.h H

private def gradingParabolicSubcomodule :
    letI := (K).adjoint; TauCeti.Subcomodule ℂ (compactGradingStabilizer P H.val) 𝔤 :=
  fixedCartanRootSubcomodule r T.h H (gradingStabilizer_fixes P H.val) q₀ {z | 0 ≤ z.re} (by
    simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule, Set.mem_ofPred_eq])

private def gradingLeviSubcomodule :
    letI := (K).adjoint; TauCeti.Subcomodule ℂ (compactGradingStabilizer P H.val) 𝔤 :=
  fixedCartanRootSubcomodule r T.h H (gradingStabilizer_fixes P H.val) l₀ {z | z.re = 0}
    (zeroRealRootSubalgebra_toSubmodule T.h H)

private def gradingRadicalSubcomodule :
    letI := (K).adjoint; TauCeti.Subcomodule ℂ (compactGradingStabilizer P H.val) 𝔤 :=
  fixedCartanRootSubcomodule r T.h H (gradingStabilizer_fixes P H.val) n {z | 0 < z.re} (by
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule, Set.mem_ofPred_eq])

private def gradingLeviPair : GKCoordinates (compactGradingStabilizer P H.val) l₀ where
  inclusion :=
    { toFun D := ⟨(K).inclusion D,
        fixedCartan_inclusion_mem_zeroRealRoot r T.h H (gradingStabilizer_fixes P H.val) D⟩
      map_add' D E := Subtype.ext ((K).inclusion.map_add D E)
      map_smul' z D := Subtype.ext ((K).inclusion.map_smul z D)
      map_lie' := fun {D E} ↦ Subtype.ext ((K).inclusion.map_lie D E) }
  adjoint := letI := (K).adjoint; (gradingLeviSubcomodule P T H).instComodule

private def gradingParabolicPair : GKCoordinates (compactGradingStabilizer P H.val) q₀ where
  inclusion := (LieSubalgebra.inclusion (zeroRealRootSubalgebra_le_nonnegative T.h H)).comp
    (gradingLeviPair P T H).inclusion
  adjoint := letI := (K).adjoint; (gradingParabolicSubcomodule P T H).instComodule

private abbrev gradingRadicalModule : LieSubmodule ℂ q₀ 𝔤 where
  toSubmodule := (n).toSubmodule
  lie_mem := fun {Y} {_v} hv ↦ nonnegative_lie_positive T.h H Y.property hv

private theorem gradingParabolic_theta
    (ht : T.h.map (complexificationLieEquiv P.theta).toLieHom = T.h)
    (hH : (H : 𝔤) ∈ P.k) (x : 𝔤) :
    P.theta.toLinearMap.baseChange ℂ x ∈ q₀ ↔ x ∈ q₀ := by
  let θ := complexificationLieEquiv P.theta
  have he : (θ.ofSubalgebras T.h T.h ht) H = H :=
    Subtype.ext (P.complexificationTheta_fixed hH)
  have hn := nonnegativeRootSubalgebra_comap_of_complex_lieEquiv θ T.h T.h ht H
  rw [he] at hn
  change x ∈ (q₀).comap θ.toLieHom ↔ x ∈ q₀
  rw [← hn]

/-- A nonzero imaginary grading gives the actual nonnegative parabolic
and the coordinate Hopf algebra of the compact stabilizer. -/
def properThetaStableParabolicOfGrading
    (hI : ∃ Y : P.kReal, (H : 𝔤) = Complex.I ⊗ₜ[ℝ] (Y : g₀))
    (hH : (H : 𝔤) ∈ P.k)
    (hreal : ∀ α : T.h.root, (α.1 H).im = 0)
    (hpos : ∀ α : T.h.root, T.rootBase.IsPos α → 0 ≤ (α.1 H).re)
    (hneg : ∃ α : T.h.root, (α.1 H).re < 0)
    (ht : T.h.map (complexificationLieEquiv P.theta).toLieHom = T.h) :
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
  proper := hneg.elim (SectionSix.negative_root_proper T H)
  theta_stable := gradingParabolic_theta P T H ht hH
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
