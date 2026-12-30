import SharedGK.Modules.Basic
import AlgebraicFPP.ConjugateLieEnveloping

noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 3500
namespace ClassicalFPP.SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]

/-- On the distinguished compact line, the second commuting action can be
moved across both the form and every operator in the first action. -/
theorem conjugate_coefficient
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ V) (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (v : V)
    (c : g →ₗ⋆[ℂ] g) (F : U g →+* U g)
    (hf : ∀ X, F (ι₀ X) = ι₀ (c X))
    (hs : ∀ z, F (algebraMap ℂ (U g) z) = algebraMap ℂ (U g) (star z))
    (ha : ∀ X, ∃ a : Module.End ℂ V, a v = d X v ∧
      (∀ Y w, a (d Y w) = d Y (a w)) ∧ ∀ x y, H (d (c X) x) y = H x (a y))
    (u t : U g) (x : V) :
    H (ρ d (F u) x) (ρ d t v) = H x (ρ d (t * u) v) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing x t with
  | «ι» X =>
    obtain ⟨a,hv,he,hh⟩ := ha X
    have hc (r : U g) (y : V) : a (ρ d r y) = ρ d r (a y) := by
      induction r using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing y with
      | «ι» Y => rw [UniversalEnvelopingAlgebra.lift_ι_apply,he]
      | algebraMap z =>
        rw [(ρ d).commutes]
        exact a.map_smul z y
      | add l r hl hr => simp only [map_add, LinearMap.add_apply, hl, hr]
      | mul l r hl hr => simp only [map_mul, Module.End.mul_apply, hl, hr]
    rw [hf, UniversalEnvelopingAlgebra.lift_ι_apply, hh, hc, hv, map_mul,
      Module.End.mul_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
  | algebraMap z =>
    rw [hs, (ρ d).commutes, map_mul, Module.End.mul_apply, (ρ d).commutes]
    change H (star z • x) (ρ d t v) = H x (ρ d t (z • v))
    rw [map_smulₛₗ, starRingEnd_apply, star_star, LinearMap.smul_apply,
      map_smul, map_smul]
  | add l r hl hr =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
      hl, hr, mul_add, map_add, LinearMap.add_apply, map_add]
  | mul l r hl hr =>
    rw [map_mul, map_mul, Module.End.mul_apply, hl, hr, mul_assoc]

/-- Equality of the two scalar actions on the centre. -/
theorem conjugate_central_scalar
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ V) (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (v : V) (hv : H v v ≠ 0)
    (c : g →ₗ⋆[ℂ] g) (F : U g →+* U g)
    (hf : ∀ X, F (ι₀ X) = ι₀ (c X))
    (hs : ∀ z, F (algebraMap ℂ (U g) z) = algebraMap ℂ (U g) (star z))
    (ha : ∀ X, ∃ a : Module.End ℂ V, a v = d X v ∧
      (∀ Y w, a (d Y w) = d Y (a w)) ∧ ∀ x y, H (d (c X) x) y = H x (a y))
    (u : U g) (r s : ℂ) (hu : ρ d u v = r • v) (hfu : ρ d (F u) v = s • v) :
    star s = r := by
  have h := conjugate_coefficient d H v c F hf hs ha u 1 v
  rw [map_one, Module.End.one_apply, one_mul, hu, hfu, map_smulₛₗ, starRingEnd_apply,
    LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at h
  exact mul_right_cancel₀ hv h

end ClassicalFPP.SectionNine
