import ClassicalFPP.SectionFourCentralOrdinaryCartanPairCompatibility
import ClassicalFPP.SectionFourCentralOrdinaryComparisonData
import ClassicalFPP.SectionFourCentralOrdinaryComparisonCompactMaps
import ClassicalFPP.SectionFourCentralOrdinaryCartanPointwise
import ClassicalFPP.OrdinaryInductionGeometry

/-! The actual nested parabolics and full compact restrictions in the
ordinary/cohomological induction comparison for the central datum. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "R" => originalContentParabolic n μ hμ
  (central_signedContent_ne_zero s hpos μ hlen hform)
local notation "P" => originalSymplecticCartanPair n
local notation "S" => centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform
local notation "A" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "B" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs

/-- The genuine SR--V geometry on the prescribed original symplectic
pair, with actual nested parabolics and the entire common compact group. -/
def centralOriginalInductionGeometry :
    OrdinaryInduction.SRV.InductionGeometry (G) B A := by
  letI := (G).isCartan
  refine {
    leviPair := centralOriginalOrdinaryLeviPair s hs hpos μ hμ hlen hform
    cartanPair := centralOriginalCommonCartanPair s hs μ hlen hform
    cartanPresentation := centralCommonCartanPresentation s hs μ hlen hform
    data := centralOriginalCommonComparisonData s hs hpos μ hμ hlen hform
    ordinaryGrading := (G).splitGrading
    ordinaryGrading_real := ⟨(G).realSplit, rfl⟩
    ordinaryGrading_noncompact := ?_
    ordinaryGrading_levi := rfl
    ordinaryGrading_roots_real := fun beta ↦
      (G).ordinary_roots_real beta (G).splitGrading rfl
    outer_parabolic := rfl
    inner_parabolic := rfl
    cartan_parabolic := rfl
    levi_le_outer := centralOriginalOrdinaryLevi_le_parabolic s hs hpos μ hμ hlen hform
    outer_retraction := centralOriginalOrdinaryLeviProjection_retraction
      s hs hpos μ hμ hlen hform
    outer_kernel := centralOriginalOrdinaryLeviProjection_kernel
      s hs hpos μ hμ hlen hform
    innerCartanLift := centralOriginalInnerCartanLift s hs hpos μ hμ hlen hform
    innerCartanLift_include := fun _ ↦ rfl
    innerCartanLift_retraction := centralOriginalInnerLeviProjection_retraction
      s hs hpos μ hμ hlen hform
    cartanLift := centralOriginalCartanLift s hs hpos μ hμ hlen hform
    cartanLift_include := fun _ ↦ rfl
    cartanLift_retraction := centralOriginalCartanLeviProjection_retraction
      s hs hpos μ hμ hlen hform
    inner_outer_retractions := centralOriginalInnerOuterProjection_compatible
      s hs hpos μ hμ hlen hform
    cartan_theta_retractions := centralOriginalCartanProjection_compatible
      s hs hpos μ hμ hlen hform
    levi_inclusion := centralOriginalOrdinaryLeviPair_inclusion
      s hs hpos μ hμ hlen hform
    levi_adjoint := centralOriginalOrdinaryLeviPair_adjoint
      s hs hpos μ hμ hlen hform
    compact_outer_surjective := centralOriginalOrdinaryComparison_outer_surjective
      s hs hpos μ hμ hlen hform
    compact_outer_kernel := centralOriginalOrdinaryComparison_outer_kernel
      s hs hpos μ hμ hlen hform
    compact_cartan_surjective := centralOriginalOrdinaryComparison_cartan_surjective
      s hs μ
    compact_maps := centralOriginalOrdinaryComparison_compact_maps
      s hs hpos μ hμ hlen hform
    compact_cartan_kernel := centralOriginalOrdinaryComparison_cartan_kernel
      s hs hpos μ hμ hlen hform
    cartan_adjoint_trivial := centralOriginalCommonCartanPair_adjoint_trivial
      s hs μ hlen hform
    cartan_inclusion := ?_
    cartan_adjoint := ?_
    splitProjection := centralOriginalSplitProjection s hs hpos μ hμ hlen hform
    splitProjection_cartan := centralOriginalSplitProjection_cartan
      s hs hpos μ hμ hlen hform
    splitProjection_orthogonal := centralOriginalSplitProjection_orthogonal
      s hs hpos μ hμ hlen hform
    inner_split := fun _ ↦ rfl
    outer_split := fun _ ↦ rfl }
  · apply Subtype.ext
    change complexificationLieEquiv (P).theta
        ((1 : ℂ) ⊗ₜ[ℝ] centralRegularRealSplit s hs) =
      -((1 : ℂ) ⊗ₜ[ℝ] centralRegularRealSplit s hs)
    rw [complexificationLieEquiv_tmul, centralRegularRealSplit_theta,
      TensorProduct.tmul_neg]
  · apply LieHom.ext
    intro D
    have hc := DFunLike.congr_fun
      (centralOriginalCommonCartanPair_original_inclusion s hs μ hlen hform) D
    have ht := DFunLike.congr_fun
      (coordinateTangentMap_comp
        (centralOriginalOrdinaryComplexRestriction s hs)
        (centralOriginalCommonOrdinaryComplexRestriction s hs μ)) D
    change (G).cartan.incl
        ((centralOriginalCommonCartanPair s hs μ hlen hform).inclusion D) =
      (P).inclusion
        (coordinateTangentMap (centralOriginalOrdinaryComplexRestriction s hs)
          (coordinateTangentMap
            (centralOriginalCommonOrdinaryComplexRestriction s hs μ) D))
    calc
      _ = (P).inclusion
          (coordinateTangentMap (centralOriginalCommonComplexRestriction s hs μ) D) := hc
      _ = (P).inclusion
          (coordinateTangentMap
            ((centralOriginalCommonOrdinaryComplexRestriction s hs μ).comp
              (centralOriginalOrdinaryComplexRestriction s hs)) D) := by
            rw [centralOriginalCommonOrdinaryComplex_comp]
      _ = _ := congrArg (P).inclusion ht
  · change ((G).cartan.incl.toLinearMap.rTensor A).comp
        (centralOriginalCommonCartanPair s hs μ hlen hform).adjoint.coact =
      (corestrictRationalComodule
        (((centralOriginalCommonOrdinaryComplexRestriction s hs μ).comp
          (centralOriginalOrdinaryComplexRestriction s hs)).toCoalgHom)
        (P).pairCoordinates.adjoint).coact.comp (G).cartan.incl.toLinearMap
    rw [centralOriginalCommonOrdinaryComplex_comp]
    exact centralOriginalCommonCartanPair_original_adjoint s hs μ hlen hform

end ClassicalFPP.SectionFour
