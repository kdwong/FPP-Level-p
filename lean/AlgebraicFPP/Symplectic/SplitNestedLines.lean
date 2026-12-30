import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SplitProjectedLines
noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 940000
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

set_option maxHeartbeats 890000 in
include hfix in
theorem nested_lines
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hl : (originalNativeCompactWeightData n).IsLowest
      (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (ht : (originalNativeCompactWeightData n).IsHighestWeight δ (ωμ))
    (δ₀ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hY : (Y).IsIrreducible)
    (hl₀ : (D₀).IsLowest (Y).coaction δ₀)
    (ht₀ : (D₀).IsHighestWeight δ₀ (ων))
    (J : ABPTV.CorrespondingLeviDatum (T) (Y₀) (ων) (β))
    (S₀ : SelectedFactors μ hμ F hm ho hd Z)
    (S₁ : SelectedFactors (ν) (hν) F hm ho hu J)
    {Ξ : OrdinaryLines}
    (hΞ : NormalLines (residualObject d S₀) (retainedRow μ F)
      (retainedRow_antitone μ F hμ) Ξ) :
    NormalLines (residualObject u S₁) (retainedRow (ν) F)
      (retainedRow_antitone (ν) F (hν)) Ξ := by
  have hprojection := selected_projection μ hμ F hm ho G gm go hd hc hu hfix Z V S δ hX hl ht δ₀ hY hl₀ ht₀ J
  have ee := twice_card μ hμ F hm ho G gm go
  exact lines_of_projection d u (Γ := (R).leviPairConjugation (C).realAdjoint)
    (Γ' := (U).leviPairConjugation (T).realAdjoint)
    (Z := Z.inducing) (J := J.inducing) S₀ S₁ (a₀)
    ee (twice_axes μ hμ F hm ho G gm go ee) (retainedRow μ F) (retainedRow (ν) F)
    (retainedRow_antitone μ F hμ) (retainedRow_antitone (ν) F (hν))
    (twice_row μ hμ F hm ho G gm go ee) J.irreducible.1
    (i₀) (nested_zero_extends μ hμ F hm ho G gm go hd hc hu hfix)
    hprojection hΞ


end Retained

end ClassicalFPP.SectionFour
