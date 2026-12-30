import AlgebraicFPP.Symplectic.InducedTensorFactor
import AlgebraicFPP.Symplectic.SplitNestedGrades
import AlgebraicFPP.Symplectic.SplitRetainedLowest
import AlgebraicFPP.Symplectic.GradedSummandInduction
import AlgebraicFPP.Symplectic.LieTensorProjection
import ClassicalFPP.SectionFourOriginalCompactConnected

/-! Descent of the relative subquotient to the retained symplectic group. -/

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

/-- Relative induction restricts to a multiple of induction from an
irreducible Harish-Chandra module on the retained Levi. The given
symplectic factor is a subquotient of this induction. -/
theorem inducing_factor
    (δ : CompactType (compactSymplecticCoordinateAlgebra n))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation n) X).IsIrreducible)
    (hl : (originalNativeCompactWeightData n).IsLowest
      (ABPTV.inCoordinates (splitSymplecticPresentation n) X).coaction δ)
    (ht : (originalNativeCompactWeightData n).IsHighestWeight δ (ωμ)) :
    ∃ M : Representations.{0} (U).leviPair, M.IsHarishChandra ∧ M.IsIrreducible ∧
      Representations.IsSubquotient (Y) ((U).rightCohomologicalInduction (U).degree M) ∧
      ∃ g : Z.inducing.V →ₗ[ℂ] M.V, g ≠ 0 ∧
        ∀ x v, g (Z.inducing.action ((i₀) x) v) = M.action x (g v) := by
  have rel := relative μ hμ F hm ho G gm go hd hc δ hX hl ht Z V
  have induce := (A).induction (N) (i₀) (fun _ ↦ rfl)
    ((U).leviPairConjugation (T).realAdjoint).coordinate (T).leviConnected
  exact induced_factor_of_tensor (N) (U) (i₀) (fun x ↦ (E) (x,0)) induce
    Z.inducing V.inducing (Y) S.Y.V Z.harishChandra Z.irreducible rel.1
    (tensor c S) (T).ambientPoints (compactOriginalCoordinate_connected r)
    (lowest μ hμ (G ∘ F) (cm) (co) hc V S).1 V.irreducible.1

end Retained

end ClassicalFPP.SectionFour
