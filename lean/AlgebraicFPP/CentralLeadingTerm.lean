import AlgebraicFPP.CharacterProjection
import AlgebraicFPP.InvariantPrincipalSymbol

/-! Lifting the restriction of an invariant principal symbol to the center. -/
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
  (he : InvariantExtension j p)

include hp hB hb hs ho he in
/-- If compact-invariant polynomials on the complement extend, each
commuting operator agrees with a central element up to the character
ideal and a term of strictly smaller degree. -/
theorem central_leading_term (n : ℕ) (u : U) (hu : u ∈ F₊ n)
    (hc : ∀ X, Commute (i₀ (j X)) u) :
    ∃ z : Z, u-z.val ∈ (F₋ n) ⊔ (J₀) := by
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
  obtain ⟨S,hS,_,hlow⟩ := exists_enveloping_symmetrization (g := g) n
  obtain ⟨a,ha⟩ := exists_enveloping_symmetrization_eq_mod_previous n S hlow u hu
  obtain ⟨E,hE⟩ := exists_symmetricPower_perfect_pairing B hB n
  obtain ⟨F,hF,hpF⟩ := he n (E a) (fun X ↦
    invariant_principal_symbol n S hS hlow B hb E hE (j X) u (hc X) a ha)
  obtain ⟨b,rfl⟩ := E.surjective F
  obtain ⟨πₙ,hπₙ,_⟩ := existsUnique_symmetricPower_map π n
  have eq := projected_symbol_eq n B E hE π πₙ hπₙ hadj b a (fun X ↦ hpF _ (hmem X))
  refine ⟨⟨S b,central_symmetrization n S hS B hb E hE b hF⟩,?_⟩
  let M := (F₋ n) ⊔ (J₀)
  have hm : u - S a ∈ M := (show (F₋ n) ≤ M from le_sup_left) ha
  have hproj := principal_symbol_project j ζ n S hlow π πₙ hπₙ hπ
  have ha' := hproj a
  have hb' := hproj b
  rw [eq] at hb'
  have hm' := M.add_mem hm (M.sub_mem ha' hb')
  rw [sub_sub_sub_cancel_right,sub_add_sub_cancel] at hm'
  exact hm'

end ClassicalFPP.ABPTV
