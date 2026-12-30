import AlgebraicFPP.ParameterCoefficient
import AlgebraicFPP.CharacterPowers

/-! Enveloping operators on a one-parameter family of inducing lines. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open UniversalEnvelopingAlgebra
variable {g k : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing k] [LieAlgebra ℂ k]
  (j : k →ₗ⁅ℂ⁆ g) (ζ : k → ℂ)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "Z" => Subalgebra.center ℂ (U)
local notation "i₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "L₀" => UniversalEnvelopingAlgebra.lift ℂ
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct
local notation "I₀" => compactCharacterIdeal j ζ
local notation "J₀" => Submodule.restrictScalars ℂ (I₀)
local notation "F₋" n:arg => pbwFiltrationPrevious ℂ g n
local notation "F₊" n:arg => pbwFiltration ℂ g n
variable (ℓ : Module.Dual ℂ g) (Ω : ℝ → Module.Dual ℂ (UniversalEnvelopingAlgebra ℂ g))

/-- The matrix coefficient between an inducing functional and a compact
character vector, along the parameter line with derivative $ℓ$. On each
Lie algebra generator, subtracting a compact element gives an element of
the inducing parabolic whose powers evaluate by an affine character. -/
structure IsInducingLine (j : k →ₗ⁅ℂ⁆ g) (ζ : k → ℂ) (ℓ : Module.Dual ℂ g)
    (Ω : ℝ → Module.Dual ℂ (UniversalEnvelopingAlgebra ℂ g)) : Prop where
  vanishes : ∀ u ∈ compactCharacterIdeal j ζ, ∀ t, Ω t u = 0
  powers : ∀ X : g, ∃ (Y : k) (b : ℂ), ∀ (t : ℝ) (n : ℕ),
    Ω t ((i₀ (X - j Y)) ^ n) = (b + (t:ℂ) * ℓ X) ^ n

variable {j ζ ℓ Ω}
namespace IsInducingLine

theorem previous (hΩ : IsInducingLine j ζ ℓ Ω) (n : ℕ)
    (ih : ∀ u ∈ F₋ n, HasParameterCoefficient n (fun t ↦ Ω t u) 0)
    (v : U) (hv : v ∈ (F₋ n) ⊔ (J₀)) :
    HasParameterCoefficient n (fun t ↦ Ω t v) 0 := by
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
  have he : (fun t ↦ Ω t (u+w)) = fun t ↦ Ω t u := by
    funext t
    rw [map_add,hΩ.vanishes w hw t,add_zero]
  rw [he]
  exact ih u hu

theorem generator_power (hΩ : IsInducingLine j ζ ℓ Ω) (n : ℕ)
    (ih : ∀ u ∈ F₋ n, HasParameterCoefficient n (fun t ↦ Ω t u) 0)
    (X : g) :
    HasParameterCoefficient n (fun t ↦ Ω t ((i₀ X)^n)) (ℓ X ^ n) := by
  obtain ⟨Y,b,hY⟩ := hΩ.powers X
  have h := power_sub_mem_compact j ζ (X-j Y) Y n
  rw [sub_add_cancel] at h
  have hh := (hΩ.previous n ih _ h).add (HasParameterCoefficient.affine_power b (ℓ X) n)
  simp only [map_sub,← hY,sub_add_cancel,zero_add] at hh
  exact hh

end IsInducingLine

end ClassicalFPP.ABPTV
