import AlgebraicFPP.Symplectic.SplitNestedOccurrence
import AlgebraicFPP.Symplectic.SplitInducingFactor
import AlgebraicFPP.Symplectic.InducingProjection

/-! Projection between the two inducing modules selected by Theorem 2.3. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1020000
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
  (F : ℝ → ℝ) (hm : Monotone F) (ho : ∀ x, F (-x) = -F x)
  (G : ℝ → ℝ) (gm : Monotone G) (go : ∀ x, G (-x) = -G x)
local notation "d" => F ∘ signedContent μ
local notation "c" => (G ∘ F) ∘ signedContent μ
local notation "cm" => gm.comp hm
local notation "co" => compose_odd F ho G go
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "ν" => retainedRow μ (G ∘ F)
local notation "hν" => retainedRow_antitone μ (G ∘ F) hμ
local notation "u" => F ∘ signedContent (ν)
local notation "a₀" => contentLevelIndex c 0
local notation "e" => zeroFirstProductAxes c
local notation "c₁" => c ∘ (e).symm ∘ Sum.inr
local notation "Pₑ" => originalGradedLeviPair k (c₁)
local notation "Lₑ" => originalGradedLevi k (c₁)
local notation "E" => zeroFactorProductLieEquiv c
variable (hd : (F ∘ signedContent μ) ≠ 0) (hc : ((G ∘ F) ∘ signedContent μ) ≠ 0)
local notation "R" => contentTransformParabolic n μ hμ F hm ho hd
local notation "Q" => contentTransformParabolic n μ hμ (G ∘ F) (cm) (co) hc
local notation "C" => contentTransformBottomLayerCartan n μ hμ F hm ho hd
local notation "B" => contentTransformBottomLayerCartan n μ hμ (G ∘ F) (cm) (co) hc
local notation "α" => originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))
local notation "ωμ" => originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
local notation "N" => nested μ hμ F hm ho G gm go hd hc
variable (hu : (F ∘ signedContent (retainedRow μ (G ∘ F))) ≠ 0) (hfix : ∀ x, G x ≠ 0 → G x = x)
local notation "U" => contentTransformParabolic r (ν) (hν) F hm ho hu
local notation "T" => contentTransformBottomLayerCartan r (ν) (hν) F hm ho hu
local notation "β" => originalNativeCompactWeight r (fun i ↦ (signedContent (ν) i : ℂ))
local notation "ων" => originalNativeCompactWeight r (fun i ↦ ((ν) i : ℂ))
local notation "A" => summand μ hμ F hm ho G gm go hd hc hu hfix
local notation "L" => (A).levi (N)
local notation "i₀" => (A).leviHom.comp (LieHom.inl ℂ (U).l (Lₑ))
variable {X : HC.{0} (splitSymplecticPresentation n).pair}
  (Z : ABPTV.CorrespondingLeviDatum
    (contentTransformBottomLayerCartan n μ hμ F hm ho hd) X
   
    (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))))
  (V : ABPTV.CorrespondingLeviDatum
    (contentTransformBottomLayerCartan n μ hμ (G ∘ F) (gm.comp hm) (compose_odd F ho G go) hc) X
   
    (originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) (originalNativeCompactWeight n (fun i ↦ (signedContent μ i : ℂ))))
  (S : SelectedFactors μ hμ (G ∘ F) (gm.comp hm) (compose_odd F ho G go) hc V)
local notation "ax" => zeroContentProductAxes c
local notation "c₂" => c ∘ (ax).symm ∘ Sum.inr
local notation "h₂" => zeroContentProductAxes_zero_grading c
local notation "Y₀" => zeroGradeObject (c₂) (h₂) S.W S.W_harishChandra
local notation "Y" => ABPTV.inCoordinates (splitSymplecticPresentation r) (Y₀)
local notation "D₀" => originalNativeCompactWeightData r

/-- The selected module for the smaller parabolic is a quotient of
the restriction of the selected finer module to the inner Levi ideal. -/
theorem selected_projection
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hl : (originalNativeCompactWeightData n).IsLowest
      (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (ht : (originalNativeCompactWeightData n).IsHighestWeight δ (ωμ))
    (δ₀ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hY : (Y).IsIrreducible)
    (hl₀ : (D₀).IsLowest (Y).coaction δ₀)
    (ht₀ : (D₀).IsHighestWeight δ₀ (ων))
    (J : ABPTV.CorrespondingLeviDatum (T) (Y₀) (ων) (β)) :
    ∃ g : Z.inducing.V →ₗ[ℂ] J.inducing.V, Function.Surjective g ∧
      ∀ x v, g (Z.inducing.action ((i₀) x) v) = J.inducing.action x (g v) := by
  refine (inducing_factor μ hμ F hm ho G gm go hd hc hu hfix Z V S δ hX hl ht).elim fun M hM ↦ ?_
  refine hM.2.2.2.elim fun g hg ↦ ?_
  exact (T).projection_to_inducing (P := originalSymplecticCartanPair r)
    («Q» := U) («D» := D₀) («X» := Y₀) («V» := Z.inducing.V)
    (contentTransformBottomLayerInput r (ν) (hν) F hm ho hu (Y₀) δ₀ hY hl₀ ht₀)
    J (Z.inducing.action.comp (i₀)) M hM.1 hM.2.1
    (inner_occurrence μ hμ F hm ho G gm go hd hc hu hfix Z J M g hg.1 hg.2)
    hM.2.2.1 g hg.1 hg.2

end Retained

end ClassicalFPP.SectionFour
