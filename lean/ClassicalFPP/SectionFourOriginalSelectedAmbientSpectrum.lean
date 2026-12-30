import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourOriginalBottomInput
import ClassicalFPP.SectionFourOriginalAmbientParameterSpectrum

/-! The common real ambient spectrum of any actual corresponding fine datum. -/
noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true
namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The actual given ambient module fixes the real absolute spectrum
of its corresponding fine parameter, including the nilradical shift. -/
theorem originalContent_corresponding_real_absoluteSpectrum
    (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
    (C : BottomLayerCartan (originalNativeCompactWeightData n) (originalContentParabolic n μ hμ hc))
    (X : HC.{0} (splitSymplecticPresentation n).pair) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (w α : C.Weight) (Z : ABPTV.CorrespondingLeviDatum C X w α)
    (Λ : Module.Dual ℂ (originalContentParabolic n μ hμ hc).C.h)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ))
    (hΛ : ∀ i, ((originalNativeFullWeightBasis n).repr Λ i).im = 0) :
    (∀ i, ((originalNativeFullWeightBasis n).repr
      (Z.parameter + (originalContentParabolic n μ hμ hc).rhoU) i).im = 0) ∧
    coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis n)
      (Z.parameter + (originalContentParabolic n μ hμ hc).rhoU) =
        coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis n) Λ := by
  letI : Nontrivial X.obj.V := hX.1
  obtain ⟨v, hv⟩ := exists_ne (0 : X.obj.V)
  have hchar : (originalLowestPositiveCartan n μ hμ).centralCharacter
      (Z.parameter + (originalContentParabolic n μ hμ hc).rhoU) =
        (originalLowestPositiveCartan n μ hμ).centralCharacter Λ := by
    ext z
    exact smul_left_injective ℂ hv ((Z.character_shift z v).symm.trans (hχ z v))
  exact originalNative_centralCharacter_real_absoluteSpectrum n μ hμ _ Λ hchar hΛ

end ClassicalFPP.SectionFour
