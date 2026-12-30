import AlgebraicFPP.InducingFiltration
import AlgebraicFPP.RegularRealSection
import AlgebraicFPP.CharacterProjection

/-! Lowering the filtration of an operator whose restrictions to all inducing lines vanish. -/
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
variable [FiniteDimensional ℂ g] (p : Submodule ℂ g)
  (hp : IsCompl p j.range.toSubmodule)
  (B : LinearMap.BilinForm ℂ g) (hB : B.Nondegenerate)
  (hb : ∀ X u v : g, B ⁅X,u⁆ v = -B u ⁅X,v⁆)
  (hs : ∀ x y, B x y = B y x)
  (ho : ∀ Y ∈ p, ∀ X, B Y (j X) = 0)
variable {ι : Type*} [Fintype ι] (φ : (ι → ℂ) →ₗ[ℂ] g)
  (hφ : ∀ y, φ y ∈ p) (hst : ∀ Y : k, ∀ X ∈ p, ⁅j Y,X⁆ ∈ p)
  (w : ι → ℂ) (hr : ∀ X ∈ p, ∃ y, ∃ A : k, X = φ y + ⁅j A,φ w⁆)

include hp hB hb hs ho hφ hst hr in
theorem inducing_leading_term (n : ℕ) (u : U) (hu : u ∈ F₊ n)
    (hc : ∀ X, Commute (i₀ (j X)) u)
    (hv : ∀ x : ι → ℝ, ∃ Ω, IsInducingLine j ζ (B (φ (fun i ↦ (x i:ℂ)))) Ω ∧
      ∀ t, Ω t u = 0) :
    u ∈ (F₋ n) ⊔ (J₀) := by
  obtain ⟨S,hS,_,hlow⟩ := exists_enveloping_symmetrization (g := g) n
  obtain ⟨a,ha⟩ := exists_enveloping_symmetrization_eq_mod_previous n S hlow u hu
  obtain ⟨E,hE⟩ := exists_symmetricPower_perfect_pairing B hB n
  have hzero : ∀ Y ∈ p, diagonalValue (E a) Y = 0 := by
    refine invariant_zero_of_real φ j p hφ hst w hr (E a) (fun X ↦
      invariant_principal_symbol n S hS hlow B hb E hE (j X) u (hc X) a ha) ?_
    intro x
    obtain ⟨Ω,hΩ,h⟩ := hv x
    exact inducing_symbol_zero B hB _ hΩ n S hlow E hE u a ha h
  let π := p.projection j.range.toSubmodule hp
  have hπ (X : g) : ∃ Y, X = π X + j Y := by
    obtain ⟨Y,hY⟩ := show X - π X ∈ j.range from Submodule.sub_projection_mem hp X
    change j Y = X - π X at hY
    exact ⟨Y,by rw [hY]; abel⟩
  have hmem (X : g) : π X ∈ p := Submodule.projection_apply_mem hp X
  have hadj (y x : g) : B y (π x) = B (π y) x := by
    have h (u v : g) : B (π u) v = B (π u) (π v) := by
      obtain ⟨Y,hY⟩ := hπ v
      calc
        _ = B (π u) (π v + j Y) := congrArg (B (π u)) hY
        _ = _ := by rw [map_add,ho _ (hmem u),add_zero]
    rw [hs y,h x y,h y x,hs (π x)]
  obtain ⟨πₙ,hπₙ,_⟩ := existsUnique_symmetricPower_map π n
  have he : πₙ a = πₙ 0 := projected_symbol_eq n B E hE π πₙ hπₙ hadj a 0
    (fun Y ↦ (hzero _ (hmem Y)).trans (by simp [diagonalValue]))
  have hproj := principal_symbol_project j ζ n S hlow π πₙ hπₙ hπ a
  rw [he,map_zero,map_zero,sub_zero] at hproj
  have hl : (F₋ n) ≤ (F₋ n) ⊔ (J₀) := le_sup_left
  simpa only [sub_add_cancel] using ((F₋ n) ⊔ (J₀)).add_mem (hl ha) hproj

end ClassicalFPP.ABPTV
