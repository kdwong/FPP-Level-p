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

private theorem stableKernel_inclusion_range
    {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    {P : AlgebraicPair B g} {X Y : PairModule P} {f : X.V →ₗ[ℂ] Y.V}
    (hf : X.Intertwines Y f) :
    LinearMap.range (PairModule.stableKernel hf).inclusion = LinearMap.ker f := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact v.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-- Construct normalized relative induction from a rational Levi retraction
and its adjoint kernel, with the inherited compact action. -/
def relativeDataOfProjection {A B g l : Type u}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieRing l] [LieAlgebra ℂ l]
    (P : AlgebraicPair A g) (K : AlgebraicPair B l)
    (O : AlgebraicPair B g) (r : AlgebraicPair.CompactRestriction P O)
    (S : LieSubalgebra ℂ g) (Q : AlgebraicPair B S)
    (hi : S.incl.comp Q.inclusion = O.inclusion)
    (ha : (S.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
      O.adjoint.coact.comp S.incl.toLinearMap)
    (p : S →ₗ⁅ℂ⁆ l) (hpi : p.comp Q.inclusion = K.inclusion)
    (hpa : (p.toLinearMap.rTensor B).comp Q.adjoint.coact =
      K.adjoint.coact.comp p.toLinearMap)
    (ho : EnvelopingCoaction.PreservesBracket O.adjoint)
    (hq : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (hdq : ∀ D x, LinearMap.tensorComponent (tangentFunctional B D) (Q.adjoint.coact x) =
      ⁅Q.inclusion D, x⁆)
    (hk : EnvelopingCoaction.PreservesBracket K.adjoint)
    (hdk : ∀ D x, LinearMap.tensorComponent (tangentFunctional B D) (K.adjoint.coact x) =
      ⁅K.inclusion D, x⁆) : RelativeNormalizedInductionData P K := by
  let X := PairModule.adjointModule Q hq hdq
  letI : FiniteDimensional ℂ X.V := inferInstanceAs (FiniteDimensional ℂ S)
  let Y := PairModule.inflate p hpi hpa (PairModule.adjointModule K hk hdk)
  have hf : X.Intertwines Y p.toLinearMap := ⟨fun x v ↦ p.map_lie x v, hpa.symm⟩
  let N := PairModule.stableKernel hf
  let R := N.asPairModule
  let j : R.V →ₗ[ℂ] g := S.incl.toLinearMap.comp N.inclusion
  refine
    { parabolic := S
      ambientPair := O
      compact := r
      parabolicPair := Q
      parabolic_inclusion := hi
      parabolic_adjoint := ha
      projection := p
      projection_inclusion := hpi
      projection_adjoint := hpa
      radical := R
      radical_finite := ?_
      radicalEmbedding := j
      radical_injective := fun _ _ h ↦ Subtype.val_injective (Subtype.val_injective h)
      radical_range := ?_
      radical_adjoint := ?_
      radical_action := ?_
      ambient_bracket := ho }
  · exact FiniteDimensional.of_injective N.inclusion Subtype.val_injective
  · change LinearMap.range (S.incl.toLinearMap.comp N.inclusion) = _
    rw [LinearMap.range_comp, stableKernel_inclusion_range hf]
    rfl
  · letI := R.coaction
    letI := Q.adjoint
    letI := O.adjoint
    let f := PairModule.toComoduleHom N.inclusion_intertwines
    let k : TauCeti.Comodule.Hom ℂ B S g := ⟨S.incl.toLinearMap, ha⟩
    exact (k.comp f).map_coact
  · intro x v
    exact congrArg (fun y : S ↦ (y : g)) (N.inclusion_intertwines.1 x v)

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
