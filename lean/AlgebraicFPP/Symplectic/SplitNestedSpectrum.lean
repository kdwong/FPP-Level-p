import AlgebraicFPP.Symplectic.SplitNestedCharacter
import AlgebraicFPP.Symplectic.SplitCharacterFibre
import AlgebraicFPP.Symplectic.SplitRetainedSpectrum

/-! Restored infinitesimal parameters of two nested inducing modules. -/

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


open RealFineSupport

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
local notation "b₀" => originalNativeFullWeightBasis r
local notation "b" => originalNativeFullWeightBasis n

/-- An equivariant projection to the intrinsic inducing module restricts
the signed infinitesimal coordinates along the ordered inclusion of the
retained axes. No regularity of the infinitesimal character is required. -/
theorem projected_spectrum (Z : Representations.{0} (R).leviPair)
    (ψ : Module.Dual ℂ (R).C.h) (hZ : (R).HasLeviInfinitesimalCharacter Z ψ)
    (M : Representations.{0} (U).leviPair) (hM : M.IsIrreducible)
    (ξ : Module.Dual ℂ (U).C.h) (hξ : (U).HasLeviInfinitesimalCharacter M ξ)
    (g : Z.V →ₗ[ℂ] M.V) (hg : Function.Surjective g)
    (hl : ∀ x v, g (Z.action ((i₀) x) v) = M.action x (g v)) :
    (Finset.univ.filter fun i ↦ u i ≠ 0).val.map
      (signedPair u ((fun j ↦ ((b).repr (ψ + (R).rhoU) j).re) ∘ (a₀))) =
    (Finset.univ.filter fun i ↦ u i ≠ 0).val.map
      (signedPair u (fun i ↦ ((b₀).repr (ξ + (U).rhoU) i).re)) := by
  letI : Nontrivial M.V := hM.1
  obtain ⟨v,hv⟩ := exists_ne (0 : M.V)
  have hp := inner_character μ hμ F hm ho G gm go hd hc hu hfix Z ψ hZ M g hg hl
  have h := signed_character r (ν) (hν) F hm ho hu M v hv _ ξ hp hξ
  let f (par : Module.Dual ℂ (originalNativeFullCartan r)) :=
    (Finset.univ.filter fun i ↦ u i ≠ 0).val.map
      (signedPair u (fun i ↦ ((b₀).repr par i).re))
  have hRestore := congrArg f (restore_inner μ hμ F hm ho G gm go hd hc hu hfix ψ)
  simpa only [f, zeroFactorFullParameter_coordinates, Function.comp_def] using hRestore.trans h

end Retained

end ClassicalFPP.SectionFour
