import AlgebraicFPP.CharacterPowers
import AlgebraicFPP.InvariantExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingSymmetrization

/-! Projection of a principal symbol along the compact Lie algebra. -/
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
variable (n : ℕ) (S : Sym[ℂ]^n g →ₗ[ℂ] UniversalEnvelopingAlgebra ℂ g)
  (hlow : ∀ v : Fin n → g, S (SymmetricPower.tprod ℂ v) -
    ((List.ofFn v).map ⇑(UniversalEnvelopingAlgebra.ι ℂ)).prod ∈ pbwFiltrationPrevious ℂ g n)
variable (π : g →ₗ[ℂ] g) (πₙ : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n g)
  (hπₙ : ∀ v : Fin n → g,
    πₙ (SymmetricPower.tprod ℂ v) = SymmetricPower.tprod ℂ (π ∘ v))

include hlow hπₙ in
theorem principal_symbol_project [FiniteDimensional ℂ g]
    (hπ : ∀ X, ∃ Y, X = π X + j Y) (a : Sym[ℂ]^n g) :
    S a - S (πₙ a) ∈ (F₋ n) ⊔ (J₀) := by
  let M := (F₋ n) ⊔ (J₀)
  have hl : (F₋ n) ≤ M := le_sup_left
  let L : Submodule ℤ g := ⊤
  have h : Submodule.span ℂ {t : Sym[ℂ]^n g | ∃ X ∈ L,
      t = SymmetricPower.tprod ℂ (fun _ : Fin n ↦ X)} ≤ M.comap (S - S.comp πₙ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨X,_,rfl⟩
    change (S - S.comp πₙ) (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ X)) ∈ M
    rw [LinearMap.sub_apply,LinearMap.comp_apply,hπₙ]
    have hx := hl (hlow (fun _ ↦ X))
    have hy := hl (hlow (fun _ ↦ π X))
    simp only [List.ofFn_const,List.map_replicate,List.prod_replicate] at hx hy
    obtain ⟨Y,hY⟩ := hπ X
    have hd : (i₀ X) ^ n - (i₀ (π X)) ^ n ∈ M := by
      have hm := power_sub_mem_compact j ζ (π X) Y n
      rw [← hY] at hm
      exact hm
    have ht := M.sub_mem (M.add_mem hx hd) hy
    rw [sub_add_sub_cancel,sub_sub_sub_cancel_right] at ht
    exact ht
  rw [span_symmetricPower_diagonal_of_integer_submodule L (Module.finBasis ℂ g)
    (fun _ ↦ Submodule.mem_top) n] at h
  exact h (Submodule.mem_top (x := a))

end ClassicalFPP.ABPTV
