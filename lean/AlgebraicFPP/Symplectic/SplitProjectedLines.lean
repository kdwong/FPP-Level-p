import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SplitNestedQuotient
import AlgebraicFPP.Symplectic.SplitInducingProjection
import AlgebraicFPP.Symplectic.SplitNestedRows

/-! The ordinary parameter of the innermost symplectic tensor factor. -/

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

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

namespace Retained
set_option maxRecDepth 4096

section
variable {A₀ A₁ B₀ B B₁ g₀ g₁ : Type}
  [CommRing A₀] [HopfAlgebra ℝ A₀] [CommRing A₁] [HopfAlgebra ℝ A₁]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [LieRing g₁] [LieAlgebra ℝ g₁] [FiniteDimensional ℝ g₁]
  [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  [CommRing B₀] [HopfAlgebra ℂ B₀] [CommRing B] [HopfAlgebra ℂ B]
  [CommRing B₁] [HopfAlgebra ℂ B₁]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {P₁ : CartanPair A₁ g₁} [P₁.pairCoordinates.Presentation]
  {R : ProperThetaStableParabolic P B₀} [R.ambientPair.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
variable {I A l : Type} [CommRing I] [HopfAlgebra ℝ I]
  [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
  {S : GKCoordinates (ℂ ⊗[ℝ] A) l} [S.Presentation]
  {N : NestedNormalizedParabolicData R Q}
  {U : ProperThetaStableParabolic P₁ B₁} [U.ambientPair.Presentation]
private theorem nested_levi_inclusion (a : GradedSummand R Q U S) (x : U.l) :
    ((a.leviHom.comp (LieHom.inl ℂ U.l l)) x).val =
      (a.lie (x.val, (0 : l))).val := rfl

end

section Residual
variable {n : ℕ} (c : Fin n → ℝ)
local notation "r" => (contentLevelIndexSet c 0).card
local notation "k" => (nonzeroContentIndexSet c).card
local notation "ax" => zeroContentProductAxes c
local notation "c₁" => c ∘ (ax).symm ∘ Sum.inl
local notation "c₂" => c ∘ (ax).symm ∘ Sum.inr
local notation "h₂" => zeroContentProductAxes_zero_grading c
local notation "P" => originalGradedLeviPair n c
variable {Γ : PairConjugation (originalGradedLeviPair n c)} {M : Representations.{0} (originalGradedLeviPair n c)}
  (S : LeviTensorFactors c (zeroContentProductAxes c)
    (fun i j hij ↦ zeroContentProductAxes_abs_disjoint c i j (congrArg abs hij)) Γ M)

/-- The zero factor in the original symplectic coordinates. -/
abbrev residualObject : HC.{0} (splitSymplecticPresentation r).pair :=
  zeroGradeObject (c₂) (h₂) S.W S.W_harishChandra

end Residual

/-- A surjection for the smaller Levi preserves the line data on equal
ordered collections of residual axes. -/
theorem lines_of_projection {n r : ℕ} (d : Fin n → ℝ) (u : Fin r → ℝ)
    {Γ : PairConjugation (originalGradedLeviPair n d)}
    {Γ' : PairConjugation (originalGradedLeviPair r u)}
    {Z : Representations.{0} (originalGradedLeviPair n d)}
    {J : Representations.{0} (originalGradedLeviPair r u)}
    (S : LeviTensorFactors d (zeroContentProductAxes d)
      (fun i j hij ↦ zeroContentProductAxes_abs_disjoint d i j (congrArg abs hij)) Γ Z)
    (S' : LeviTensorFactors u (zeroContentProductAxes u)
      (fun i j hij ↦ zeroContentProductAxes_abs_disjoint u i j (congrArg abs hij)) Γ' J)
    (a : Fin r → Fin n)
    (e : (contentLevelIndexSet d 0).card = (contentLevelIndexSet u 0).card)
    (ha : ∀ i, a (contentLevelIndex u 0 (Fin.cast e i)) = contentLevelIndex d 0 i)
    (η : Fin (contentLevelIndexSet d 0).card → ℤ)
    (η' : Fin (contentLevelIndexSet u 0).card → ℤ)
    (hη : Antitone η) (hη' : Antitone η')
    (he : ∀ i, η' (Fin.cast e i) = η i) (hn : Nontrivial J.V)
    (j : originalGradedLevi r u → originalGradedLevi n d)
    (hj : ∀ x, ExtendsOn a (j x).val x.val)
    (h : ∃ g : Z.V →ₗ[ℂ] J.V, Function.Surjective g ∧
      ∀ x v, g (Z.action (j x) v) = J.action x (g v))
    {Ξ : OrdinaryLines} (hx : NormalLines (residualObject d S) η hη Ξ) :
    NormalLines (residualObject u S') η' hη' Ξ := by
  refine h.elim fun g hg ↦ ?_
  exact residual_lines (P := originalGradedLeviPair n d) (Q := originalGradedLeviPair r u)
    (fun x ↦ x.val) (fun x ↦ x.val) Subtype.val_injective a
    (contentLevelIndex d 0) (contentLevelIndex u 0) e ha η η' hη hη' he Z J hn
    j hj g hg.1 hg.2 (isResidual d S) (isResidual u S') hx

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
set_option maxHeartbeats 480000 in
include hfix in
theorem nested_zero_extends (x : (U).l) :
    ExtendsOn (contentLevelIndex c 0) ((i₀) x).val x.val := by
  rw [nested_levi_inclusion]
  exact zero_extends c x.val

end Retained

end ClassicalFPP.SectionFour
