import SharedGK.Modules.Basic
import ClassicalFPP.CentralShiftPolynomial
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacters

noncomputable section
open Langlands.RealCoveringGroups
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V W E : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup E] [Module ℂ E]
    (a : g →ₗ⁅ℂ⁆ Module.End ℂ V) (b : g →ₗ⁅ℂ⁆ Module.End ℂ W)
    (c : g →ₗ⁅ℂ⁆ Module.End ℂ E) (γ : g → g)
    (f : V →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (h : W →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (hf : ∀ X x y, f (a X x) y = f x (- c (γ X) y))
    (hh : ∀ X x y, h (b X x) y = h x (- c (γ X) y))

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "L" => UniversalEnvelopingAlgebra.lift ℂ

include γ c hf hh

/-- Equality of two matrix coefficients on the common second module
persists under every enveloping operator in the first variable. -/
theorem paired_coefficients (u : U) (v : V) (w : W)
    (he : ∀ y, f v y = h w y) :
    ∀ y, f (L a u v) y = h (L b u w) y := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v w with
  | «ι» X =>
    intro y
    rw [UniversalEnvelopingAlgebra.lift_ι_apply,UniversalEnvelopingAlgebra.lift_ι_apply,
      hf,hh,he]
  | algebraMap z =>
    intro y
    rw [(L a).commutes,(L b).commutes]
    change f (z • v) y = h (z • w) y
    rw [map_smulₛₗ,map_smulₛₗ,LinearMap.smul_apply,LinearMap.smul_apply,he]
  | add u u' hu hu' =>
    intro y
    simp only [map_add,LinearMap.add_apply,hu v w he,hu' v w he]
  | mul u u' hu hu' =>
    rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply]
    exact hu _ _ (hu' v w he)

/-- If the two coefficients agree and are nonzero, their infinitesimal
characters agree. No irreducibility on the common module is required. -/
theorem paired_central_characters
    {χ ψ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ}
    (ha : HasInfinitesimalCharacter a χ) (hb : HasInfinitesimalCharacter b ψ)
    (v : V) (w : W) (he : ∀ y, f v y = h w y) (y : E) (hy : f v y ≠ 0) :
    χ = ψ := by
  apply AlgHom.ext
  intro z
  have h₁ := paired_coefficients a b c γ f h hf hh z.val v w he y
  rw [ha z,hb z,map_smulₛₗ,map_smulₛₗ,LinearMap.smul_apply,LinearMap.smul_apply,
    ← he y,smul_eq_mul,smul_eq_mul] at h₁
  exact (starRingEnd ℂ).injective (mul_right_cancel₀ hy h₁)

end ClassicalFPP.ABPTV
