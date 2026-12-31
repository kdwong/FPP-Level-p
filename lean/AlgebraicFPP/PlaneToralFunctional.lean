import SharedGK.Modules.Basic
import AlgebraicFPP.RegularSection
import AlgebraicFPP.InvariantPrincipalSymbol

/-! Restriction of invariant functionals on the enveloping algebra to
the powers of elements in a regular section. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.InvariantDifferentials
attribute [local instance 100] LieRing.ofAssociativeRing
open TauCeti.UniversalEnvelopingAlgebra

variable {g W : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (φ : W →ₗ[ℂ] g)
  (w : W) (h : ∀ X : g, ∃ y : W, ∃ A : g, X = φ y + ⁅A,φ w⁆)
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "i₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "F₋" n:arg => pbwFiltrationPrevious ℂ g n
local notation "F₊" n:arg => pbwFiltration ℂ g n

include h in
private theorem section_zero {n : ℕ} (t : Module.Dual ℂ (Sym[ℂ]^n g))
    (ht : ∀ X : g, InvariantAt t X)
    (he : ∀ y, diagonalValue t (φ y) = 0) : t = 0 := by
  have hi : ∀ X : g, InvariantAt (0 : Module.Dual ℂ (Sym[ℂ]^n g)) X := by
    intro X x
    simp
  have H := diagonal_eq_of_regular_section (LieHom.id : g →ₗ⁅ℂ⁆ g)
    ⊤ φ (fun _ ↦ Submodule.mem_top) (fun _ _ _ ↦ Submodule.mem_top) w
    (fun X _ ↦ h X) 0 t hi ht he
  apply symmetricPower_dual_eq_of_diagonal
  intro X
  exact H X Submodule.mem_top

variable (f : Module.Dual ℂ (UniversalEnvelopingAlgebra ℂ g))
    (hi : ∀ X : g, ∀ u : UniversalEnvelopingAlgebra ℂ g, f ⁅i₀ X,u⁆ = 0)
    (hf : ∀ y, ∀ n : ℕ, f (i₀ (φ y) ^ n) = 0)

include h hi hf in
theorem zero_on_enveloping : ∀ u, f u = 0 := by
  have step (n : ℕ) (ih : ∀ u ∈ F₋ n, f u = 0) (u : U) (hu : u ∈ F₊ n) : f u = 0 := by
    obtain ⟨S,hS,_,hlow⟩ := exists_enveloping_symmetrization (g := g) n
    obtain ⟨a,ha⟩ := exists_enveloping_symmetrization_eq_mod_previous n S hlow u hu
    have h₁ (X : g) : InvariantAt (f.comp S) X := by
      obtain ⟨D,hD⟩ := exists_symmetricPower_factor_sum (LieAlgebra.ad ℂ g X) n
      intro x
      have hd : ⁅(i₀ X : U), S (SymmetricPower.tprod ℂ x)⁆ =
          S (D (SymmetricPower.tprod ℂ x)) :=
        LinearMap.congr_fun (enveloping_symmetrization_comp_ad n X S D hS hD) _
      have he := hi X (S (SymmetricPower.tprod ℂ x))
      rw [hd,hD,map_sum,map_sum] at he
      exact he
    have h₂ (y : W) : diagonalValue (f.comp S) (φ y) = 0 := by
      have he := ih _ (hlow (fun _ ↦ φ y))
      rw [map_sub] at he
      apply (sub_eq_zero.mp he).trans
      change f ((List.ofFn (fun _ : Fin n ↦ φ y)).map ⇑i₀).prod = 0
      rw [List.map_ofFn]
      change f (List.ofFn (fun _ : Fin n ↦ i₀ (φ y))).prod = 0
      rw [List.ofFn_const,List.prod_replicate]
      exact hf y n
    have hz := section_zero φ w h (f.comp S) h₁ h₂
    have he := ih _ ha
    rw [map_sub] at he
    exact (sub_eq_zero.mp he).trans (LinearMap.congr_fun hz a)
  have hall (n : ℕ) : ∀ u ∈ F₊ n, f u = 0 := by
    induction n with
    | zero =>
      apply step
      intro u hu
      rw [pbwFiltrationPrevious_zero,Submodule.mem_bot] at hu
      rw [hu,map_zero]
    | succ n ih => exact step (n+1) ih
  intro u
  obtain ⟨n,hn⟩ := exists_mem_pbwFiltration ℂ g u
  exact hall n u hn

#print axioms zero_on_enveloping
end ClassicalFPP.ABPTV.InvariantDifferentials
