import AlgebraicFPP.Symplectic.SplitLeviProjection
import AlgebraicFPP.Symplectic.FactorCharacter
import AlgebraicFPP.Symplectic.FibrePermutation
import ClassicalFPP.ParabolicRhoShift

/-! Restriction of the restored fine parameter along a symplectic summand. -/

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

/-- The ambient and inner positive systems give the same half-sum
on the Cartan of the retained summand. -/
theorem full_rho (H : originalNativeFullCartan r) :
    (Q).C.rho ((iH) H) = (originalLowestPositiveCartan r (ν) (hν)).rho H := by
  let D₀ := originalLowestPositiveCartan r (ν) (hν)
  have hi (x : positiveRootSubalgebra D₀.h D₀.positiveElement) :
      (E) (x.val,0) ∈ (Q).leviPositiveRootSubalgebra :=
    (positive_iff μ hμ c (ν) (hν) (hs) x.val).mpr x.property
  have hL := positiveFactor_rhoL (Q) D₀ (E) (iH)
    (zeroFactorCartanInclusion_square c) hi
    (positive_projection μ hμ (G ∘ F) (cm) (co) hc (ν) (hν) (hs)) H
  rw [(Q).rho_eq_rhoL_add_rhoU]
  exact (LinearMap.congr_fun (restored_projection μ hμ (G ∘ F) (cm) (co) hc (Q).rhoL) H).trans hL

include gm go hc hfix in
/-- The contribution of the finer nilradical restricts to that of the
intrinsic parabolic of the retained factor. -/
theorem restricted_rho (H : originalNativeFullCartan r) :
    (R).rhoU ((iH) H) = (U).rhoU H := by
  have hL := positiveLeviFactor_rhoL (U) (R) (L) (iH)
    (cartan_left μ hμ F hm ho G gm go hd hc hu hfix)
    (positive_inner μ hμ F hm ho G gm go hd hc hu hfix)
    (positive_outer μ hμ F hm ho G gm go hd hc hu hfix) H
  have he : (R).C.rho ((iH) H) = (U).C.rho H :=
    full_rho μ hμ F hm ho G gm go hc H
  have he' := ((LinearMap.congr_fun (R).rho_eq_rhoL_add_rhoU ((iH) H)).symm.trans
    he).trans (LinearMap.congr_fun (U).rho_eq_rhoL_add_rhoU H)
  have he : (U).rhoL H + (R).rhoU ((iH) H) = (U).rhoL H + (U).rhoU H :=
    (congrArg (fun z : ℂ ↦ z + (R).rhoU ((iH) H)) hL.symm).trans he'
  exact add_left_cancel he

include gm go hc hfix in
theorem restore_inner (ψ : Module.Dual ℂ (R).C.h) :
    zeroFactorFullParameter c (ψ + (R).rhoU) =
      zeroFactorFullParameter c ψ + (@id (Module.Dual ℂ (originalNativeFullCartan r)) (U).rhoU) := by
  apply LinearMap.ext
  intro H
  exact congrArg (ψ ((iH) H) + ·) (restricted_rho μ hμ F hm ho G gm go hd hc hu hfix H)

/-- Restriction of the Levi character through an equivariant quotient
along the retained Lie ideal. -/
theorem inner_character (Z : Representations.{0} (R).leviPair)
    (ψ : Module.Dual ℂ (R).C.h) (hZ : (R).HasLeviInfinitesimalCharacter Z ψ)
    (M : Representations.{0} (U).leviPair) (g : Z.V →ₗ[ℂ] M.V) (hg : Function.Surjective g)
    (hl : ∀ x v, g (Z.action ((i₀) x) v) = M.action x (g v)) :
    (U).HasLeviInfinitesimalCharacter M (zeroFactorFullParameter c ψ) :=
  PolarRestriction.factor_character (R) (U) (L) (iH) (pH)
    (cartan_left μ hμ F hm ho G gm go hd hc hu hfix)
    (cartan_right μ hμ F hm ho G gm go hd hc hu hfix)
    (positive_inner μ hμ F hm ho G gm go hd hc hu hfix)
    (positive_outer μ hμ F hm ho G gm go hd hc hu hfix)
    Z ψ hZ M g hg (i₀) hl (LieEquiv.refl : (U).l ≃ₗ⁅ℂ⁆ (U).l)
    (PolarRestriction.Fibre.fixesCenter_refl _) rfl

end Retained

end ClassicalFPP.SectionFour
