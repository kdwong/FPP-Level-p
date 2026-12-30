import AlgebraicFPP.InducingLinePolynomial
import AlgebraicFPP.InvariantPrincipalSymbol

/-! The highest coefficient on an inducing line is the restriction of the principal symbol. -/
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
variable {j ζ} [FiniteDimensional ℂ g]
variable (n : ℕ) (S : Sym[ℂ]^n g →ₗ[ℂ] UniversalEnvelopingAlgebra ℂ g)
  (hS : ∀ v : Fin n → g, S (SymmetricPower.tprod ℂ v) =
    (n.factorial : ℂ)⁻¹ • ∑ e : Equiv.Perm (Fin n),
      ((List.ofFn (v ∘ e)).map ⇑(UniversalEnvelopingAlgebra.ι ℂ)).prod)
  (hlow : ∀ v : Fin n → g, S (SymmetricPower.tprod ℂ v) -
    ((List.ofFn v).map ⇑(UniversalEnvelopingAlgebra.ι ℂ)).prod ∈ pbwFiltrationPrevious ℂ g n)
variable (B : LinearMap.BilinForm ℂ g)
  (hb : ∀ X u v : g, B ⁅X,u⁆ v = -B u ⁅X,v⁆)
  (E : Sym[ℂ]^n g ≃ₗ[ℂ] Module.Dual ℂ (Sym[ℂ]^n g))
  (hE : ∀ x y : Fin n → g, E (SymmetricPower.tprod ℂ x) (SymmetricPower.tprod ℂ y) =
    (n.factorial : ℂ)⁻¹ * ∑ e : Equiv.Perm (Fin n), ∏ i, B (y i) (x (e i)))
variable (H : g) {Ω : ℝ → Module.Dual ℂ (UniversalEnvelopingAlgebra ℂ g)}
  (hΩ : IsInducingLine j ζ (B H) Ω)

include hΩ hlow hE in
theorem symmetrization_coefficient
    (ih : ∀ u ∈ F₋ n, HasParameterCoefficient n (fun t ↦ Ω t u) 0)
    (a : Sym[ℂ]^n g) :
    HasParameterCoefficient n (fun t ↦ Ω t (S a)) (diagonalValue (E a) H) := by
  let L : Submodule ℤ g := ⊤
  have ha : a ∈ Submodule.span ℂ {v : Sym[ℂ]^n g | ∃ X ∈ L,
      v = SymmetricPower.tprod ℂ (fun _ : Fin n ↦ X)} := by
    rw [span_symmetricPower_diagonal_of_integer_submodule L (Module.finBasis ℂ g)
      (fun _ ↦ Submodule.mem_top) n]
    exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨X,_,rfl⟩ := h
    have hp := hlow (fun _ ↦ X)
    simp only [List.ofFn_const,List.map_replicate,List.prod_replicate] at hp
    have hs := (ih _ hp).add (hΩ.generator_power n ih X)
    simp only [map_sub,sub_add_cancel,zero_add] at hs
    have he := symmetricPower_pairing_diagonal B n E.toLinearMap hE X H
    change diagonalValue (E (SymmetricPower.tprod ℂ (fun _ : Fin n ↦ X))) H = _ at he
    rw [he]
    exact hs
  | zero =>
    simp only [map_zero,diagonalValue,LinearMap.zero_apply]
    exact HasParameterCoefficient.of_zero fun _ ↦ rfl
  | add u v _ _ hu hv =>
    simp only [map_add,diagonalValue,LinearMap.add_apply]
    exact hu.add hv
  | smul c u _ hu =>
    simp only [map_smul,diagonalValue,LinearMap.smul_apply]
    exact hu.smul c

include hΩ hlow hE in
theorem inducing_symbol_coefficient
    (ih : ∀ u ∈ F₋ n, HasParameterCoefficient n (fun t ↦ Ω t u) 0)
    (u : U) (a : Sym[ℂ]^n g) (ha : u - S a ∈ F₋ n) :
    HasParameterCoefficient n (fun t ↦ Ω t u) (diagonalValue (E a) H) := by
  have h := (ih _ ha).add (symmetrization_coefficient n S hlow B E hE H hΩ ih a)
  simpa only [map_sub,sub_add_cancel,zero_add] using h

end ClassicalFPP.ABPTV
