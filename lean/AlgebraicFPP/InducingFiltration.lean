import AlgebraicFPP.InducingLineSymbol

/-! Polynomial dependence on the inducing parameter for every filtered enveloping operator. -/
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
variable {j ζ} [FiniteDimensional ℂ g] (B : LinearMap.BilinForm ℂ g) (hB : B.Nondegenerate)
  (H : g) {Ω : ℝ → Module.Dual ℂ (UniversalEnvelopingAlgebra ℂ g)}
  (hΩ : IsInducingLine j ζ (B H) Ω)

include hB hΩ in
theorem inducing_polynomial_previous (n : ℕ) (u : U) (hu : u ∈ F₋ n) :
    HasParameterCoefficient n (fun t ↦ Ω t u) 0 := by
  induction n generalizing u with
  | zero =>
    rw [pbwFiltrationPrevious_zero,Submodule.mem_bot] at hu
    subst u
    exact HasParameterCoefficient.of_zero fun _ ↦ map_zero _
  | succ n ih =>
    rw [pbwFiltrationPrevious_succ] at hu
    obtain ⟨S,_,_,hlow⟩ := exists_enveloping_symmetrization (g := g) n
    obtain ⟨a,ha⟩ := exists_enveloping_symmetrization_eq_mod_previous n S hlow u hu
    obtain ⟨E,hE⟩ := exists_symmetricPower_perfect_pairing B hB n
    exact (inducing_symbol_coefficient n S hlow B E hE H hΩ ih u a ha).succ

variable (n : ℕ) (S : Sym[ℂ]^n g →ₗ[ℂ] UniversalEnvelopingAlgebra ℂ g)
  (hS : ∀ v : Fin n → g, S (SymmetricPower.tprod ℂ v) =
    (n.factorial : ℂ)⁻¹ • ∑ e : Equiv.Perm (Fin n),
      ((List.ofFn (v ∘ e)).map ⇑(UniversalEnvelopingAlgebra.ι ℂ)).prod)
  (hlow : ∀ v : Fin n → g, S (SymmetricPower.tprod ℂ v) -
    ((List.ofFn v).map ⇑(UniversalEnvelopingAlgebra.ι ℂ)).prod ∈ pbwFiltrationPrevious ℂ g n)
variable (E : Sym[ℂ]^n g ≃ₗ[ℂ] Module.Dual ℂ (Sym[ℂ]^n g))
  (hE : ∀ x y : Fin n → g, E (SymmetricPower.tprod ℂ x) (SymmetricPower.tprod ℂ y) =
    (n.factorial : ℂ)⁻¹ * ∑ e : Equiv.Perm (Fin n), ∏ i, B (y i) (x (e i)))

include hB hΩ hlow hE in
/-- Vanishing of all the matrix coefficients on the parameter line forces
the principal symbol to vanish on its direction. -/
theorem inducing_symbol_zero (u : U) (a : Sym[ℂ]^n g) (ha : u - S a ∈ F₋ n)
    (hv : ∀ t, Ω t u = 0) : diagonalValue (E a) H = 0 :=
  (inducing_symbol_coefficient n S hlow B E hE H hΩ
    (inducing_polynomial_previous B hB H hΩ n) u a ha).eq_zero hv

end ClassicalFPP.ABPTV
