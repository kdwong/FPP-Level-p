import AlgebraicFPP.SimpleCoefficient
import AlgebraicFPP.Symplectic.SplitRetainedLowest
import ClassicalFPP.SectionFourGradedHighestCriterion
import ClassicalFPP.RightInductionLeviTypeDisplacement
import ClassicalFPP.PrescribedLeviAdmissibilityAndUniqueness

/-! Occurrence of the prescribed type in terms of the diagonal and
strictly upper triangular compact tangent actions. -/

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


open TauCeti.Comodule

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

local notation "had" => originalContentTransform_adapted n μ hμ F hm ho

/-- A highest vector of the occurring compact type, regarded as a vector
of the actual inducing module. -/
theorem inducing_highest (Z : ABPTV.CorrespondingLeviDatum (C) X (ωμ) (α)) :
    ∃ v, OriginalNativeMatrixHighestVector c Z.inducing.coaction
      (originalNativeCompactWeightCoordinates n Z.lowestWeight) v := by
  obtain ⟨v,hv,hd,hp⟩ := originalAdaptedCartan_native_matrix_of_highest n μ hμ c hc (had)
    (C) Z.lowestType Z.lowestWeight Z.lowest.2.1
  letI := Z.lowestType.action
  letI := Z.inducing.coaction
  obtain ⟨f,hf⟩ := Z.lowest.1
  have hi := simple_hom_injective Z.lowestType.action Z.inducing.coaction Z.lowestType.simple.2 f hf
  refine ⟨f v,fun h ↦ hv (hi (h.trans (map_zero f.toLinearMap).symm)),?_,?_⟩
  · intro ζ b hb
    rw [differential_natural,hd ζ b hb]
    exact map_smul f.toLinearMap _ _
  intro ζ hD
  rw [differential_natural,hp ζ hD]
  exact map_zero f.toLinearMap

/-- For the smaller Levi it suffices to exhibit a vector satisfying
the prescribed matrix equations. -/
theorem occurrence_of_matrix
    (Z : ABPTV.CorrespondingLeviDatum (C) X (ωμ) (α))
    (M : Representations.{0} (Q).leviPair) (v : M.V)
    (hv : OriginalNativeMatrixHighestVector c M.coaction
      (originalNativeCompactWeightCoordinates n Z.lowestWeight) v) :
    Z.lowestType.Occurs M.coaction := by
  have h : (C).HasLeviHighestWeight M.coaction Z.lowestWeight := by
    letI := M.coaction
    refine ⟨v,hv.1,?_,?_⟩
    · intro H
      have ht := hv.2.1 ((C).tangent H) (originalNativeCompactCartanCoordinates n H)
        (originalAdaptedCartan_nativeTangent_diagonal n μ hμ c hc (had) (C) H)
      rw [← originalNativeCompactWeight_eval_coordinates n Z.lowestWeight H] at ht
      exact ht
    intro Y hY
    exact hv.2.2 Y (originalAdaptedCartan_nativeTangent_positive n μ hμ c hc (had) Y hY)
  obtain ⟨σ,hs,hσ⟩ := (C).exists_occurring_leviType_of_highest M Z.lowestWeight h
  exact (C).leviType_occurs_of_same_highestWeight M Z.lowestType σ Z.lowestWeight
    Z.lowest.2.1 hσ hs

end Retained

end ClassicalFPP.SectionFour
