import AlgebraicFPP.Symplectic.SplitRetainedTensor
import AlgebraicFPP.Symplectic.SplitFactorCharacter
import AlgebraicFPP.Symplectic.SplitRetainedRow
import ClassicalFPP.SectionFourContentStagesSelectedCharacter
import ClassicalFPP.SectionFourOriginalSelectedAmbientSpectrum
import AlgebraicFPP.HCBottomLayer

/-! The infinitesimal character of a selected symplectic factor. -/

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

namespace Retained

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hm : Monotone F) (ho : ∀ x, F (-x) = -F x)
  (hc : F ∘ signedContent μ ≠ 0)
local notation "c" => F ∘ signedContent μ
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "Q" => contentTransformParabolic n μ hμ F hm ho hc
local notation "C" => contentTransformBottomLayerCartan n μ hμ F hm ho hc
local notation "α" => originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))
local notation "ωμ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "ax" => zeroContentProductAxes c
local notation "c₁" => c ∘ (ax).symm ∘ Sum.inl
local notation "c₂" => c ∘ (ax).symm ∘ Sum.inr
local notation "h₂" => zeroContentProductAxes_zero_grading c

variable {X : HC.{0} (splitSymplecticPresentation n).pair}

/-- A factorization of the selected coarser Levi with the exterior factor first. -/
abbrev SelectedFactors
    (Z : ABPTV.CorrespondingLeviDatum (C) X (ωμ) (α)) :=
  LeviTensorFactors c (ax)
    (fun i j hij ↦ zeroContentProductAxes_abs_disjoint c i j (congrArg abs hij))
    ((Q).leviPairConjugation (C).realAdjoint) Z.inducing

variable (Z : ABPTV.CorrespondingLeviDatum
    (contentTransformBottomLayerCartan n μ hμ F hm ho hc) X
   
    (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))))
  (S : SelectedFactors μ hμ F hm ho hc Z)
local notation "Y₀" => zeroGradeObject (c₂) (h₂) S.W S.W_harishChandra
variable (hf : signedContent μ ≠ 0)
local notation "Qfine" => originalContentParabolic n μ hμ hf
local notation "Cfine" => originalContentBottomLayerCartan n μ hμ hf
variable (ν : Fin ((contentLevelIndexSet (F ∘ signedContent μ) 0).card) → ℤ) (hν : Antitone ν)
  (hs : ∀ i, site ν i = site μ (contentLevelIndex (F ∘ signedContent μ) 0 i))
local notation "C₀" => originalLowestPositiveCartan r ν hν

include hs in
/-- The retained tensor factor inherits the restriction of the
restored parameter of the ambient fine selected representation. -/
theorem selected_character
    (δ : CompactType (compactSymplecticCoordinateAlgebra n)) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hδ : (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ) (hweight : (D).IsHighestWeight δ (ωμ))
    (Zfine : ABPTV.CorrespondingLeviDatum (Cfine) X (ωμ) (α)) :
    let Ψ := @Add.add (Module.Dual ℂ (originalNativeFullCartan n)) inferInstance
      Zfine.parameter (Qfine).rhoU
    HasInfinitesimalCharacter (Y₀).obj.lieAction ((C₀).centralCharacter (zeroFactorFullParameter c Ψ)) := by
  intro Ψ
  let ψ : Module.Dual ℂ (Q).C.h :=
    @Sub.sub (Module.Dual ℂ (originalNativeFullCartan n)) inferInstance Ψ (Q).rhoU
  have hZ : (Q).HasLeviInfinitesimalCharacter Z.inducing ψ :=
    contentTransform_selected_character_common_ambient n μ hμ hf F hm ho hc δ hX hδ hweight Zfine Z
  obtain ⟨T, hT, hLie⟩ := tensor c S
  letI : Nontrivial S.Y.V := S.Y_irreducible.1
  obtain ⟨w, hw⟩ := exists_ne (0 : S.Y.V)
  have hχ := factor_character μ hμ F hm ho hc ν hν hs Z.inducing ψ hZ
    (Y₀).obj.lieAction T hT.1 hLie w hw
  have he : @Add.add (Module.Dual ℂ (originalNativeFullCartan n)) inferInstance ψ (Q).rhoU = Ψ :=
    sub_add_cancel Ψ (show Module.Dual ℂ (originalNativeFullCartan n) from (Q).rhoU)
  exact Eq.mp (congrArg (fun Λ : Module.Dual ℂ (originalNativeFullCartan n) ↦
    HasInfinitesimalCharacter (Y₀).obj.lieAction
      ((C₀).centralCharacter (zeroFactorFullParameter c Λ))) he) hχ

include hs in
/-- A real ambient infinitesimal character supplies the real parameter
required to apply the inducing assertion to the selected factor. -/
theorem selected_real_character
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
      ∀ j, ((originalNativeFullWeightBasis r).repr ψ₀ j).im = 0 := by
  intro Ψ ψ₀
  have hfine := (originalContent_corresponding_real_absoluteSpectrum n μ hμ hf
    (Cfine) X hX (ωμ) (α) Zfine Λ hΛ hreal).1
  refine ⟨selected_character μ hμ F hm ho hc Z S hf ν hν hs δ hX hδ hweight Zfine, ?_⟩
  intro j
  exact (congrArg Complex.im (zeroFactorFullParameter_coordinates c Ψ j)).trans
    (hfine (contentLevelIndex c 0 j))

end Retained

end ClassicalFPP.SectionFour
