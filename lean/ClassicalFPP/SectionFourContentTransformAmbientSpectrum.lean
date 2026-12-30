import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourContentSegmentCoordinates
import ClassicalFPP.SectionFourOriginalAmbientParameterSpectrum

/-! The original ambient spectral gap for every actual transformed selected datum. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)
  (X : HC.{0} (splitSymplecticPresentation n).pair)
  (I : ABPTV.BottomLayerInput (contentTransformBottomLayerCartan n μ hμ F hmono hodd hs) X)
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))
local notation "Q" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "Z" => I.selectedLevi h23
local notation "Ψ" => (Z).parameter + (Q).rhoU
local notation "e" => originalNativeFullWeightBasis n

/-- The actual parameter selected by 2.3 is real and has exactly the
absolute native spectrum of the given ambient infinitesimal character. -/
theorem contentTransform_selected_real_absoluteSpectrum
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible) (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ((Q).C.centralCharacter Λ))
    (hΛ : ∀ i, ((e).repr Λ i).im = 0) :
    (∀ i, ((e).repr (Ψ) i).im = 0) ∧
      coordinateAbsoluteRealSpectrum (e) (Ψ) = coordinateAbsoluteRealSpectrum (e) Λ := by
  letI : Nontrivial X.obj.V := hX.1
  obtain ⟨v, hv⟩ := exists_ne (0 : X.obj.V)
  have hchar : (Q).C.centralCharacter (Ψ) = (Q).C.centralCharacter Λ := by
    ext z
    exact smul_left_injective ℂ hv (((Z).character_shift z v).symm.trans (hχ z v))
  exact originalNative_centralCharacter_real_absoluteSpectrum n μ hμ (Ψ) Λ hchar hΛ

/-- Every coordinate in the constructed signed root frame satisfies the
original ambient gap alternative. No local spectral matching is assumed. -/
theorem contentTransform_selected_gap
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible) (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ((Q).C.centralCharacter Λ))
    (hΛ : ∀ i, ((e).repr Λ i).im = 0)
    (hvalues : ∀ i, (F ∘ signedContent μ) i = -1 ∨
      (F ∘ signedContent μ) i = 0 ∨ (F ∘ signedContent μ) i = 1)
    {ℓ h : ℝ} (hgap : ∀ i, |((e).repr Λ i).re| ≤ ℓ ∨ h ≤ |((e).repr Λ i).re|) :
    ∀ i, |((contentTransformSegmentCoordinates n μ hμ F hmono hodd hs hvalues
      (Z).parameter).basis.repr (Ψ) i).re| ≤ ℓ ∨
        h ≤ |((contentTransformSegmentCoordinates n μ hμ F hmono hodd hs hvalues
          (Z).parameter).basis.repr (Ψ) i).re| := by
  have he := (contentTransform_selected_real_absoluteSpectrum n μ hμ F hmono hodd hs
    X I h23 hX Λ hχ hΛ).2
  intro i
  have hi : |((e).repr (Ψ) i).re| ∈ coordinateAbsoluteRealSpectrum (e) (Ψ) :=
    Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  rw [he] at hi
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hi
  have hbound : |((e).repr (Ψ) i).re| ≤ ℓ ∨ h ≤ |((e).repr (Ψ) i).re| := hj ▸ hgap j
  rw [contentTransformSegmentCoordinates_repr]
  change |(if (F ∘ signedContent μ) i < 0 then -((e).repr (Ψ) i)
    else (e).repr (Ψ) i).re| ≤ ℓ ∨ h ≤
      |(if (F ∘ signedContent μ) i < 0 then -((e).repr (Ψ) i) else (e).repr (Ψ) i).re|
  split_ifs <;> simpa only [Complex.neg_re, abs_neg] using hbound

end ClassicalFPP.SectionFour
