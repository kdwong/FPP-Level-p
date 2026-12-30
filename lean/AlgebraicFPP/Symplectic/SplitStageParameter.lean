import AlgebraicFPP.Symplectic.SplitSelectedSpectrum
import AlgebraicFPP.Symplectic.SplitCentralLines
import ClassicalFPP.SectionFourSymplecticTheorem23

/-! The three parts of the fine parameter on a selected symplectic factor. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

namespace Retained
set_option maxRecDepth 4096

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
local notation "ωμ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))

variable (X : HC.{0} (splitSymplecticPresentation n).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hl : (originalNativeCompactWeightData n).IsLowest
      (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (ht : (originalNativeCompactWeightData n).IsHighestWeight δ (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))))
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))

variable (d : RealFineSupport) (hd : RealFineAt μ hμ X δ hX hl ht h23 d)
  (F : ℝ → ℝ) (hm : Monotone F) (ho : ∀ x, F (-x) = -F x)
  (hc : F ∘ signedContent μ ≠ 0)
local notation "c" => F ∘ signedContent μ
local notation "V" => (contentTransformBottomLayerInput n μ hμ F hm ho hc
  X δ hX hl ht).selectedLevi h23

section Lines

variable (S : SelectedFactors μ hμ F hm ho hc ((contentTransformBottomLayerInput n μ hμ F hm ho hc X δ hX hl ht).selectedLevi h23))
local notation "r" => (contentLevelIndexSet c 0).card
local notation "ν" => retainedRow μ (F)
local notation "hν" => retainedRow_antitone μ (F) hμ
local notation "Y₀" => residualObject c S
local notation "Y" => ABPTV.inCoordinates (splitSymplecticPresentation r) (Y₀)
local notation "D₀" => originalNativeCompactWeightData r
local notation "ων" => originalNativeCompactWeight r (fun i ↦ ((ν) i : ℂ))

include hd in
theorem parameter_of_lines (hf : ∀ x, F x ≠ 0 → F x = x)
    (Ξ : OrdinaryLines) (hΞ : d.HasLines Ξ) (hp : ∀ i, 0 ≤ Ξ.x i)
    (hs : ∀ (δ₀ : CompactType (compactSymplecticCoordinateAlgebra r))
        (hY : (Y).IsIrreducible)
        (hl₀ : (D₀).IsLowest (Y).coaction δ₀)
        (ht₀ : (D₀).IsHighestWeight δ₀ (ων))
        (h₂₃ : ABPTV.Theorem23Statement (originalSymplecticCartanPair r)),
      SelectedLines (ν) (hν) (Y₀) δ₀ hY hl₀ ht₀ h₂₃ Ξ (R := fun k ↦ @NormalLines k)) :
    HasSplitParameter r (Y₀).obj (d.restrict F) := by
  obtain ⟨hY,δ₀,hl₀,ht₀⟩ := lowest μ hμ F hm ho hc (V) S
  let h₂₃ := symplecticTheorem23 r
  obtain ⟨h₁,h₂',h₃⟩ := selected_profiles μ hμ F hm ho hc (V) S hf δ hX hl ht h23 d hd
    δ₀ hY hl₀ ht₀ h₂₃
  exact ⟨(Y₀),⟨CategoryTheory.Iso.refl _⟩,(ν),(hν),δ₀,hY,hl₀,ht₀,h₂₃,
    h₁,h₂',h₃,Ξ,hs δ₀ hY hl₀ ht₀ h₂₃,hΞ,hp⟩

end Lines

include hd in
/-- When the two cuts agree, choose the factor supplied by the
original normalized ordinary quotient. -/
theorem parameter_at_central (he : F = centralContentValue) :
    ∃ S : SelectedFactors μ hμ F hm ho hc (V),
      HasSplitParameter (contentLevelIndexSet c 0).card
        (residualObject c S).obj (d.restrict F) := by
  subst F
  obtain ⟨Ξ,hs,hΞ,hp⟩ := hd.2.2.2
  obtain ⟨S,hS⟩ := (central_lines_iff μ hμ X δ hX hl ht h23 hc Ξ).mp hs
  refine ⟨S,parameter_of_lines μ hμ X δ hX hl ht h23 d hd centralContentValue
    hm ho hc S centralContentValue_fixed Ξ hΞ hp ?_⟩
  intro δ₀ hY hl₀ ht₀ h₂₃
  have hu : centralContentValue ∘ signedContent (retainedRow μ centralContentValue) = 0 := by
    rw [retainedRow_content μ centralContentValue hμ hm ho]
    funext i
    exact contentLevelIndex_level (centralContentValue ∘ signedContent μ) 0 i
  unfold SelectedLines
  dsimp only
  rw [dif_neg (not_ne_iff.mpr hu)]
  exact hS

end Retained

end ClassicalFPP.SectionFour
