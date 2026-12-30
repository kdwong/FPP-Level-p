import AlgebraicFPP.Symplectic.SplitRetainedCharacter
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourAdaptedLeviForm
import ClassicalFPP.SectionFourCentralCutCharacter
import ClassicalFPP.SectionFourContentStagesSelectedCharacter
import ClassicalFPP.SectionFourOriginalSelectedAmbientSpectrum
import ClassicalFPP.SectionFourZeroFactorInclusion
import ClassicalFPP.SectionFourZeroGradeTransport

/-! The actual central tensor factor of the coarse selected representation. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
  (hf : signedContent μ ≠ 0) (hc : centralContentValue ∘ signedContent μ ≠ 0)

local notation "c" => centralContentValue ∘ signedContent μ
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "Qfine" => originalContentParabolic n μ hμ hf
local notation "Q" => centralContentParabolic n μ hμ hc
local notation "Cfine" => originalContentBottomLayerCartan n μ hμ hf
local notation "C" => centralContentBottomLayerCartan n μ hμ hc
local notation "α" => originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))
local notation "ωμ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "ax" => zeroContentProductAxes c
local notation "c₁" => c ∘ (ax).symm ∘ Sum.inl
local notation "c₂" => c ∘ (ax).symm ∘ Sum.inr
local notation "h₂" => zeroContentProductAxes_zero_grading c

variable {X : HC.{0} (splitSymplecticPresentation n).pair}

/-- The tensor factor at the central interval of the actual selected
coarse representation, using its original invariant form. -/
abbrev CentralContentSelectedFactors
    (Z : ABPTV.CorrespondingLeviDatum (C) X (ωμ) (α)) :=
  LeviTensorFactors c (ax)
    (fun i j hij ↦ zeroContentProductAxes_abs_disjoint c i j (congrArg abs hij))
    ((Q).leviPairConjugation (C).realAdjoint) Z.inducing

variable (Z : ABPTV.CorrespondingLeviDatum (centralContentBottomLayerCartan n μ hμ hc) X
  (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))
  (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))))

/-- The original central factor exists as a genuine tensor factor of
the selected coarse Levi representation. -/
theorem centralContentSelectedFactors_exist
    (b : Z.LeviForm) (hb : b.toForm.Nondegenerate) :
    Nonempty (CentralContentSelectedFactors μ hμ hc Z) :=
  originalAdaptedLevi_factors_exist μ hμ c hc
    (originalContentTransform_adapted n μ hμ centralContentValue centralContentValue_monotone
      centralContentValue_odd) (ax) _ (zeroContentProductAxes_abs_disjoint c) (C).realAdjoint
    Z.inducing Z.irreducible (Z.inducing.admissible Z.harishChandra) b hb

variable (S : CentralContentSelectedFactors μ hμ hc Z)
local notation "Y₀" => zeroGradeObject (c₂) (h₂) S.W S.W_harishChandra
local notation "C₀" => originalLowestPositiveCartan r (centralContentFactorWeight μ)
  (centralContentFactorWeight_antitone μ hμ)

/-- The actual central tensor factor inherits the restriction of the
restored parameter of the ambient fine selected representation. -/
theorem centralContentSelectedFactor_character
    (δ : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hδ : (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ) (hweight : (D).IsHighestWeight δ (ωμ))
    (Zfine : ABPTV.CorrespondingLeviDatum (Cfine) X (ωμ) (α)) :
    let Ψ := @Add.add (Module.Dual ℂ (originalNativeFullCartan n)) inferInstance
      Zfine.parameter (Qfine).rhoU
    HasInfinitesimalCharacter (Y₀).obj.lieAction ((C₀).centralCharacter (zeroFactorFullParameter c Ψ)) :=
  Retained.selected_character μ hμ centralContentValue centralContentValue_monotone
    centralContentValue_odd hc Z S hf (centralContentFactorWeight μ)
    (centralContentFactorWeight_antitone μ hμ) (centralContentFactorWeight_site μ hμ)
    δ hX hδ hweight Zfine

/-- A real ambient infinitesimal character supplies the real parameter
required to apply the central inducing assertion to the selected factor. -/
theorem centralContentSelectedFactor_real_character
    (δ : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hδ : (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ) (hweight : (D).IsHighestWeight δ (ωμ))
    (Zfine : ABPTV.CorrespondingLeviDatum (Cfine) X (ωμ) (α))
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hΛ : HasInfinitesimalCharacter X.obj.lieAction ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ))
    (hreal : ∀ j, ((originalNativeFullWeightBasis n).repr Λ j).im = 0) :
    let Ψ := @Add.add (Module.Dual ℂ (originalNativeFullCartan n)) inferInstance
      Zfine.parameter (Qfine).rhoU
    let ψ₀ := zeroFactorFullParameter c Ψ
    HasInfinitesimalCharacter (Y₀).obj.lieAction ((C₀).centralCharacter ψ₀) ∧
      ∀ j, ((originalNativeFullWeightBasis r).repr ψ₀ j).im = 0 :=
  Retained.selected_real_character μ hμ centralContentValue centralContentValue_monotone
    centralContentValue_odd hc Z S hf (centralContentFactorWeight μ)
    (centralContentFactorWeight_antitone μ hμ) (centralContentFactorWeight_site μ hμ)
    δ hX hδ hweight Zfine Λ hΛ hreal

/-- The actual central tensor factor has a real infinitesimal parameter
whose absolute coordinates satisfy the gap in the ambient spectrum. -/
theorem centralContentSelectedFactor_real_character_gap
    (δ : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hδ : (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ) (hweight : (D).IsHighestWeight δ (ωμ))
    (Zfine : ABPTV.CorrespondingLeviDatum (Cfine) X (ωμ) (α))
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hΛ : HasInfinitesimalCharacter X.obj.lieAction ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ))
    (hreal : ∀ i, ((originalNativeFullWeightBasis n).repr Λ i).im = 0)
    {ℓ h : ℝ} (hgap : ∀ i, |((originalNativeFullWeightBasis n).repr Λ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis n).repr Λ i).re|) :
    let Ψ := @Add.add (Module.Dual ℂ (originalNativeFullCartan n)) inferInstance
      Zfine.parameter (Qfine).rhoU
    let ψ₀ := zeroFactorFullParameter c Ψ
    HasInfinitesimalCharacter (Y₀).obj.lieAction ((C₀).centralCharacter ψ₀) ∧
      (∀ j, ((originalNativeFullWeightBasis r).repr ψ₀ j).im = 0) ∧
      ∀ j, |((originalNativeFullWeightBasis r).repr ψ₀ j).re| ≤ ℓ ∨
        h ≤ |((originalNativeFullWeightBasis r).repr ψ₀ j).re| := by
  intro Ψ ψ₀
  obtain ⟨hχ, hr⟩ := centralContentSelectedFactor_real_character μ hμ hf hc Z S
    δ hX hδ hweight Zfine Λ hΛ hreal
  refine ⟨hχ, hr, fun j ↦ ?_⟩
  have hspectrum := (originalContent_corresponding_real_absoluteSpectrum n μ hμ hf
    (Cfine) X hX (ωμ) (α) Zfine Λ hΛ hreal).2
  let b := originalNativeFullWeightBasis n
  let i := contentLevelIndex c 0 j
  have hm : |(b.repr Ψ i).re| ∈ coordinateAbsoluteRealSpectrum b Ψ :=
    Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  have hm' : |(b.repr Ψ i).re| ∈ coordinateAbsoluteRealSpectrum b Λ :=
    (congrArg (fun B : Multiset ℝ ↦ |(b.repr Ψ i).re| ∈ B) hspectrum).mp hm
  unfold coordinateAbsoluteRealSpectrum at hm'
  obtain ⟨idx, _, heq⟩ := Multiset.mem_map.mp hm'
  have hcoord : |((originalNativeFullWeightBasis r).repr ψ₀ j).re| =
      |(b.repr Λ idx).re| :=
    (congrArg (fun z : ℂ ↦ |z.re|) (zeroFactorFullParameter_coordinates c Ψ j)).trans heq.symm
  exact (congrArg (fun t : ℝ ↦ t ≤ ℓ ∨ h ≤ t) hcoord).mpr (hgap idx)

end ClassicalFPP.SectionFour
