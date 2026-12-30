import AlgebraicFPP.Symplectic.SplitNestedShift
import AlgebraicFPP.Symplectic.SplitProjectedHighest
import AlgebraicFPP.Symplectic.SplitHighestOccurrence
import AlgebraicFPP.Symplectic.SeparatingProduct

/-! The intrinsic prescribed type occurs in the inducing factor. -/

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

/-- A suitable first-factor projection preserves a highest vector.
The shifted weight on the retained axes is the weight prescribed
by the lowest compact type of the smaller symplectic module. -/
theorem inner_occurrence {X : HC.{0} (splitSymplecticPresentation n).pair}
    {W : HC.{0} (splitSymplecticPresentation r).pair}
    (Z : ABPTV.CorrespondingLeviDatum (C) X (ωμ) (α))
    (J : ABPTV.CorrespondingLeviDatum (T) W (ων) (β))
    (M : Representations.{0} (U).leviPair)
    (g : Z.inducing.V →ₗ[ℂ] M.V) (hg : g ≠ 0)
    (hl : ∀ x v, g (Z.inducing.action ((i₀) x) v) = M.action x (g v)) :
    J.lowestType.Occurs M.coaction := by
  let t := (C).compactLeviLieEquiv
  letI := Module.Finite.of_injective t.toLinearEquiv.toLinearMap t.injective
  obtain ⟨v,hv⟩ := inducing_highest μ hμ F hm ho hd Z
  obtain ⟨f,hf,hL⟩ := Z.inducing.product_maps_separate (i₀) M.action
    (C).leviPoints (C).leviConnected Z.irreducible (L) (fun _ ↦ rfl) g hg hl v hv.1
  have hw : d ∘ (e).symm ∘ Sum.inl = u := by
    funext i
    change d ((e).symm (.inl i)) = u i
    rw [zeroFirstProductAxes_zero]
    exact inner_grading μ hμ F hm ho G gm go i
  have hsep (i : Fin r) (j : Fin k) : d ((e).symm (.inl i)) ≠ d ((e).symm (.inr j)) :=
    fun he ↦ (inside_lt_outside μ F G gm go i j).ne (congrArg abs he)
  have ha : originalNativeCompactWeightCoordinates n Z.lowestWeight ∘ (e).symm ∘ Sum.inl =
      originalNativeCompactWeightCoordinates r J.lowestWeight := by
    funext i
    rw [Function.comp_apply,Function.comp_apply,zeroFirstProductAxes_zero]
    exact lowest_restriction μ hμ F hm ho G gm go hd hc hu hfix Z J i
  apply occurrence_of_matrix (ν) (hν) F hm ho hu J M (f v)
  rw [← ha]
  refine projected_highest c d u hw hsep Z.inducing M f ?_ _ v hv hf
  intro Y Y₁ he w
  have eq : (R).leviPair.inclusion Y = (i₀) ((U).leviPair.inclusion Y₁) := Subtype.ext he
  exact (congrArg (fun x ↦ f (Z.inducing.action x w)) eq).trans (hL _ _)

end Retained

end ClassicalFPP.SectionFour
