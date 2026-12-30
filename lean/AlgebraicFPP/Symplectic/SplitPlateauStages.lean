import AlgebraicFPP.Symplectic.SplitStageParameter
import AlgebraicFPP.Symplectic.SplitPlateauCut

/-! The fine parameter of the actual symplectic factor in the plateau argument. -/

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
    (a : ℝ) (ha : 0 ≤ a) (hc : plateauCutValue a ∘ signedContent μ ≠ 0)
local notation "F" => plateauCutValue a
local notation "hm" => plateauCutValue_monotone a
local notation "ho" => plateauCutValue_odd a ha
local notation "c" => (F) ∘ signedContent μ
local notation "V" => (contentTransformBottomLayerInput n μ hμ (F) (hm) (ho) hc
  X δ hX hl ht).selectedLevi h23

include hd in
/-- For the cut chosen at the plateau there is a genuine tensor
factor of the selected Levi with the restricted fine parameter. -/
theorem plateau_stages (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation n) X)
    (hH : H.Nondegenerate)
    (hcut : (F) = centralContentValue ∨
      centralContentValue ∘ signedContent (retainedRow μ (F)) ≠ 0) :
    ∃ S : SelectedFactors μ hμ (F) (hm) (ho) hc (V),
      HasSplitParameter (contentLevelIndexSet c 0).card
        (residualObject c S).obj (d.restrict F) := by
  rcases hcut with he | hu
  · exact parameter_at_central μ hμ X δ hX hl ht h23 d hd (F) (hm) (ho) hc he
  obtain ⟨S⟩ := plateauCut_selected_factors_exist μ hμ a ha hc X δ hX hl ht h23 H hH
  obtain ⟨Ξ,hs,hΞ,hp⟩ := hd.2.2.2
  refine ⟨S,parameter_of_lines μ hμ X δ hX hl ht h23 d hd (F) (hm) (ho) hc S
    (fun x hx ↦ (plateauCutValue_fixed hx).1) Ξ hΞ hp ?_⟩
  intro δ₀ hY hl₀ ht₀ h₂₃
  have hg (x : ℝ) (hx : exteriorGrade a x ≠ 0) : exteriorGrade a x = x := by
    unfold exteriorGrade at hx ⊢
    split_ifs at hx ⊢ <;> first | contradiction | rfl
  exact selected_inner_lines μ hμ X δ hX hl ht h23 (exteriorGrade a)
    (exteriorGrade_monotone a) (exteriorGrade_odd a) hc S hg hu δ₀ hY hl₀ ht₀ h₂₃ hs

end Retained

end ClassicalFPP.SectionFour
