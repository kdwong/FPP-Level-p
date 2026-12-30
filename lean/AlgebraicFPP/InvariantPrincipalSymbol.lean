import AlgebraicFPP.InvariantDualSymbol
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingLeadingSymbol
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingSymmetrization

/-! The highest symbol of a commuting operator and the symmetrization of an invariant polynomial. -/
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


local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "Z" => Subalgebra.center ℂ (U)
local notation "i₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "L₀" => UniversalEnvelopingAlgebra.lift ℂ
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct
local notation "F₋" n:arg => pbwFiltrationPrevious ℂ g n
local notation "F₊" n:arg => pbwFiltration ℂ g n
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

include hb hE hS hlow in
theorem invariant_principal_symbol [Module.Finite ℂ g] (X : g) (u : U) (hu : Commute (i₀ X) u)
    (a : Sym[ℂ]^n g) (ha : u - S a ∈ F₋ n) : InvariantAt (E a) X := by
  obtain ⟨D,hD⟩ := exists_symmetricPower_factor_sum (LieAlgebra.ad ℂ g X) n
  apply (invariantAt_iff_symbol_fixed n B hb E hE X D hD a).mpr
  apply symmetricPower_eq_zero_of_symmetrization_mem_previous n S hlow
  have h := lie_ι_mem_pbwFiltrationPrevious n X ha
  have he : ⁅(i₀ X : U),S a⁆ = S (D a) :=
    LinearMap.congr_fun (enveloping_symmetrization_comp_ad n X S D hS hD) a
  have hz : ⁅(i₀ X : U),u⁆ = 0 := sub_eq_zero.mpr hu.eq
  rw [lie_sub,hz,he,zero_sub] at h
  exact (Submodule.neg_mem_iff _).mp h

include hb hE hS in
theorem central_symmetrization (a : Sym[ℂ]^n g) (ha : ∀ X, InvariantAt (E a) X) :
    S a ∈ Z := by
  apply enveloping_symmetrization_mem_center n a S hS
  intro X
  obtain ⟨D,hD⟩ := exists_symmetricPower_factor_sum (LieAlgebra.ad ℂ g X) n
  exact ⟨D,hD,(invariantAt_iff_symbol_fixed n B hb E hE X D hD a).mp (ha X)⟩

end ClassicalFPP.ABPTV
