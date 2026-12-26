import ClassicalFPP.RelativeProjectionData
import ClassicalFPP.SectionFourContentStagesAdjoint
import ClassicalFPP.SectionFourRelativeNormalizedInduction
import ClassicalFPP.PairSubquotients
import ClassicalFPP.ParabolicInflation

noncomputable section
open LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
universe u

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification

/-- Normalized relative induction for an original grading and a
coarsening, using the rationality of the original Levi projection. -/
def gradedStagesRelativeData (c : Fin n → ℝ) (F : ℝ → ℝ)
    (hproj : ((originalGradedLeviProjection n c).toLinearMap.rTensor
        (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)).comp
      (originalGradedParabolicPair n c).adjoint.coact =
        (originalGradedLeviPair n c).adjoint.coact.comp
          (originalGradedLeviProjection n c).toLinearMap) :
    RelativeNormalizedInductionData
      (originalGradedLeviPair n (F ∘ c))
      (originalGradedLeviPair n c) :=
  relativeDataOfProjection
    (originalGradedLeviPair n (F ∘ c))
    (originalGradedLeviPair n c)
    (contentStagesAmbientPair n c (F ∘ c)
      (fun i j hij ↦ congrArg F hij))
    (contentStagesCompactRestriction n c (F ∘ c)
      (fun i j hij ↦ congrArg F hij))
    (contentStagesParabolicLie n c F)
    (contentStagesParabolicPair n c F)
    (contentStagesParabolicPair_inclusion n c F)
    (contentStagesParabolicPair_adjoint n c F)
    (contentStagesLeviProjection n c F)
    (contentStagesLeviProjection_inclusion n c F)
    (by
      let B := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
      letI := (contentStagesParabolicPair n c F).adjoint
      letI := (originalGradedParabolicPair n c).adjoint
      letI := (originalGradedLeviPair n c).adjoint
      let f : TauCeti.Comodule.Hom ℂ B
          (contentStagesParabolicLie n c F) (originalGradedParabolic n c) :=
        ⟨(contentStagesParabolicLieMap n c F).toLinearMap,
          contentStagesParabolicLieMap_rational n c F⟩
      let g : TauCeti.Comodule.Hom ℂ B (originalGradedParabolic n c)
          (originalGradedLevi n c) := ⟨(originalGradedLeviProjection n c).toLinearMap, hproj⟩
      exact (g.comp f).map_coact)
    (contentStagesAmbient_preservesBracket n c (F ∘ c)
      (fun i j hij ↦ congrArg F hij))
    (contentStagesParabolic_preservesBracket n c F)
    (contentStagesParabolic_adjoint_differential n c F)
    (originalGradedLevi_preservesBracket n c)
    (originalGradedLevi_adjoint_differential n c)

/-- Canonical normalized relative-induction data inside the transformed
original Levi. The nilradical is the actual adjoint kernel of the fine
Levi projection, with its inherited rational compact action. -/
def contentStagesRelativeData (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hc : signedContent μ ≠ 0) (F : ℝ → ℝ) :
    RelativeNormalizedInductionData
      (originalGradedLeviPair n (F ∘ signedContent μ))
      (originalGradedLeviPair n (signedContent μ)) :=
  gradedStagesRelativeData n (signedContent μ) F
    (originalContentParabolic n μ hμ hc).projection_rational

theorem contentStagesRelativeData_projection (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hc : signedContent μ ≠ 0) (F : ℝ → ℝ) :
    (contentStagesRelativeData n μ hμ hc F).projection =
      contentStagesLeviProjection n (signedContent μ) F := rfl

theorem gradedStagesRelativeData_radical_range (c : Fin n → ℝ) (F : ℝ → ℝ)
    (hproj : ((originalGradedLeviProjection n c).toLinearMap.rTensor
        (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)).comp
      (originalGradedParabolicPair n c).adjoint.coact =
        (originalGradedLeviPair n c).adjoint.coact.comp
          (originalGradedLeviProjection n c).toLinearMap) :
    LinearMap.range (gradedStagesRelativeData n c F hproj).radicalEmbedding =
      (originalGradedRadical n c).toSubmodule.comap
        (originalGradedLevi n (F ∘ c)).incl.toLinearMap := by
  rw [(gradedStagesRelativeData n c F hproj).radical_range]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (contentStagesLeviProjection_kernel n c F y).mp hy
  · intro hx
    have hy : x ∈ contentStagesParabolicLie n c F :=
      originalGradedRadical_le_parabolic n c hx
    refine ⟨⟨x, hy⟩, ?_, rfl⟩
    exact (contentStagesLeviProjection_kernel n c F ⟨x, hy⟩).mpr hx

theorem contentStagesRelativeData_radical_range (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hc : signedContent μ ≠ 0) (F : ℝ → ℝ) :
    LinearMap.range (contentStagesRelativeData n μ hμ hc F).radicalEmbedding =
      (originalGradedRadical n (signedContent μ)).toSubmodule.comap
        (originalGradedLevi n (F ∘ signedContent μ)).incl.toLinearMap :=
  gradedStagesRelativeData_radical_range n (signedContent μ) F
    (originalContentParabolic n μ hμ hc).projection_rational

end ClassicalFPP.SectionFour
