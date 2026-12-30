import AlgebraicFPP.Symplectic.SplitNestedLines
import AlgebraicFPP.Symplectic.SplitZeroHermitian
import ClassicalFPP.SectionFourCentralCutSelectedLowest

/-! Persistence of the ordinary line characters for the proper inner cut. -/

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

private theorem normal_row {η ν : Fin n → ℤ} (h : η = ν)
    {ha : Antitone η} {hb : Antitone ν} {Ξ : OrdinaryLines} :
    NormalLines X η ha Ξ ↔ NormalLines X ν hb Ξ := by
  subst ν
  rfl

local notation "d" => centralContentValue ∘ signedContent μ

theorem central_lines_iff (hd : d ≠ 0) (Ξ : OrdinaryLines) :
    SelectedLines μ hμ X δ hX hl ht h23 Ξ (R := fun k ↦ @NormalLines k) ↔
      ∃ S : CentralContentSelectedFactors μ hμ hd
        ((centralContentBottomLayerInput n μ hμ hd X δ hX hl ht).selectedLevi h23),
        NormalLines (residualObject d S) (retainedRow μ centralContentValue)
          (retainedRow_antitone μ centralContentValue hμ) Ξ := by
  unfold SelectedLines
  dsimp only
  rw [dif_pos hd]
  constructor
  · rintro ⟨S,hS⟩
    exact ⟨S,(normal_row (residualObject d S) (retainedRow_central μ hμ)).mpr hS⟩
  · rintro ⟨S,hS⟩
    exact ⟨S,(normal_row (residualObject d S) (retainedRow_central μ hμ)).mp hS⟩

variable (G : ℝ → ℝ) (gm : Monotone G) (go : ∀ x, G (-x) = -G x)
local notation "F" => G ∘ centralContentValue
local notation "hm" => gm.comp centralContentValue_monotone
local notation "ho" => compose_odd centralContentValue centralContentValue_odd G go
local notation "c" => (F) ∘ signedContent μ
variable (hc : ((G ∘ centralContentValue) ∘ signedContent μ) ≠ 0)
local notation "V" => (contentTransformBottomLayerInput n μ hμ (F) (hm) (ho) hc
  X δ hX hl ht).selectedLevi h23
variable (S : SelectedFactors μ hμ (G ∘ centralContentValue) (gm.comp centralContentValue_monotone) (compose_odd centralContentValue centralContentValue_odd G go) hc
    ((contentTransformBottomLayerInput n μ hμ (G ∘ centralContentValue) (gm.comp centralContentValue_monotone) (compose_odd centralContentValue centralContentValue_odd G go) hc X δ hX hl ht).selectedLevi h23))
local notation "r" => (contentLevelIndexSet c 0).card
local notation "ν" => retainedRow μ (F)
local notation "hν" => retainedRow_antitone μ (F) hμ
local notation "Y₀" => residualObject c S
local notation "Y" => ABPTV.inCoordinates (splitSymplecticPresentation r) (Y₀)
local notation "D₀" => originalNativeCompactWeightData r
local notation "ων" => originalNativeCompactWeight r (fun i ↦ ((ν) i : ℂ))

/-- The normalized ordinary data of the central interval are unchanged
when first passing to a larger interval by cohomological induction. -/
theorem selected_inner_lines (hfix : ∀ x, G x ≠ 0 → G x = x)
    (hu : centralContentValue ∘ signedContent (ν) ≠ 0)
    (δ₀ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hY : (Y).IsIrreducible)
    (hl₀ : (D₀).IsLowest (Y).coaction δ₀)
    (ht₀ : (D₀).IsHighestWeight δ₀ (ων))
    (h₂₃ : ABPTV.Theorem23Statement (originalSymplecticCartanPair r))
    {Ξ : OrdinaryLines}
    (hs : SelectedLines μ hμ X δ hX hl ht h23 Ξ (R := fun k ↦ @NormalLines k)) :
    SelectedLines (ν) (hν) (Y₀) δ₀ hY hl₀ ht₀ h₂₃ Ξ (R := fun k ↦ @NormalLines k) := by
  have hd : d ≠ 0 := by
    intro he
    apply hc
    have h₀ := go 0
    rw [neg_zero] at h₀
    change G ∘ (d) = 0
    rw [he]
    funext i
    change G 0 = 0
    linarith
  let Z := (centralContentBottomLayerInput n μ hμ hd X δ hX hl ht).selectedLevi h23
  let J := (centralContentBottomLayerInput r (ν) (hν) hu (Y₀) δ₀ hY hl₀ ht₀).selectedLevi h₂₃
  obtain ⟨S₀,hS₀⟩ := (central_lines_iff μ hμ X δ hX hl ht h23 hd Ξ).mp hs
  obtain ⟨S₁⟩ := central_factors μ hμ (F) (hm) (ho) hc (V) S hu δ₀ hY hl₀ ht₀ h₂₃
  refine (central_lines_iff (ν) (hν) (Y₀) δ₀ hY hl₀ ht₀ h₂₃ hu Ξ).mpr ⟨S₁,?_⟩
  exact nested_lines μ hμ centralContentValue centralContentValue_monotone centralContentValue_odd
    G gm go hd hc hu hfix Z (V) S δ hX hl ht δ₀ hY hl₀ ht₀ J S₀ S₁ hS₀

end Retained

end ClassicalFPP.SectionFour
