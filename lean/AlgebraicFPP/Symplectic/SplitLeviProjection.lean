import AlgebraicFPP.Symplectic.GradedSummandProjection
import AlgebraicFPP.Symplectic.SplitNestedGrades
import AlgebraicFPP.Symplectic.SplitFactorCharacter

/-! Restriction of the Cartan and of the positive roots to the finer Levi. -/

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
local notation "j" => LieSubalgebra.inclusion (R).cartan_le_levi
local notation "j₁" => LieSubalgebra.inclusion (U).cartan_le_levi
local notation "iH" => zeroFactorCartanInclusion c
local notation "pH" => zeroFactorCartanRestriction c
local notation "hs" => retainedRow_site μ (G ∘ F) hμ (cm)
local notation "pr₁" => (LieHom.fst ℂ (U).l (Lₑ)).comp (L).symm.toLieHom

theorem first_projection (x : (R).l) :
    ((L).symm x).1.val = ((E).symm ⟨x.val,(N).levi_le x.property⟩).1 :=
  GradedSummand.first_coord («R» := R) («Q» := Q) («U» := U) (S := Pₑ) (A) (N) x

theorem cartan_left :
    (j).comp (iH) = ((L).toLieHom.comp (LieHom.inl ℂ (U).l (Lₑ))).comp (j₁) := by
  apply LieHom.ext
  intro H
  apply Subtype.ext
  exact (Cartan_inclusion c H).symm

theorem cartan_right :
    (j₁).comp (pH) = (pr₁).comp (j) := by
  apply LieHom.ext
  intro H
  apply Subtype.ext
  change ((pH) H).val = ((L).symm ((j) H)).1.val
  rw [first_projection μ hμ F hm ho G gm go hd hc hu hfix]
  exact DFunLike.congr_fun (zeroFactorCartanRestriction_square c) H

theorem positive_inner (x : (U).leviPositiveRootSubalgebra) :
    (L) (x.val,0) ∈ (R).leviPositiveRootSubalgebra :=
  (positive_iff μ hμ c (ν) (hν) (hs) x.val.val).mpr x.property

theorem positive_outer (x : (R).leviPositiveRootSubalgebra) :
    ((L).symm x.val).1 ∈ (U).leviPositiveRootSubalgebra :=
  GradedSummand.first_positive («R» := R) («Q» := Q) («U» := U) (S := Pₑ) (A) (N)
    (positive_projection μ hμ (G ∘ F) (cm) (co) hc (ν) (hν) (hs)) x

end Retained

end ClassicalFPP.SectionFour
