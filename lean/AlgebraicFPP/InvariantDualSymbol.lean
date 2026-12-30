import AlgebraicFPP.InvariantExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymmetricPowerBilinearForm

/-! Duality for invariant symmetric tensors and orthogonal projections. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] (n : ℕ)
variable (B : LinearMap.BilinForm ℂ g)
  (hb : ∀ X u v : g, B ⁅X,u⁆ v = -B u ⁅X,v⁆)
  (E : Sym[ℂ]^n g ≃ₗ[ℂ] Module.Dual ℂ (Sym[ℂ]^n g))
  (hE : ∀ x y : Fin n → g, E (SymmetricPower.tprod ℂ x) (SymmetricPower.tprod ℂ y) =
    (n.factorial : ℂ)⁻¹ * ∑ e : Equiv.Perm (Fin n), ∏ i, B (y i) (x (e i)))

include hb hE in
theorem invariantAt_iff_symbol_fixed (X : g) (D : Module.End ℂ (Sym[ℂ]^n g))
    (hD : ∀ v : Fin n → g, D (SymmetricPower.tprod ℂ v) =
      ∑ i, SymmetricPower.tprod ℂ (Function.update v i ⁅X,v i⁆)) (a : Sym[ℂ]^n g) :
    InvariantAt (E a) X ↔ D a = 0 := by
  have he (v : Fin n → g) : E (D a) (SymmetricPower.tprod ℂ v) =
      -(∑ i, E a (SymmetricPower.tprod ℂ (Function.update v i ⁅X,v i⁆))) := by
    have h := symmetricPower_perfect_pairing_skew B n E.toLinearMap hE (LieAlgebra.ad ℂ g X)
      (hb X) D hD a (SymmetricPower.tprod ℂ v)
    rw [hD,map_sum] at h
    exact h
  constructor
  · intro h
    apply E.injective
    rw [map_zero]
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) g)
    intro v
    rw [he,h v,neg_zero,LinearMap.zero_apply]
  · intro h v
    have h' := he v
    rw [h,map_zero,LinearMap.zero_apply] at h'
    exact neg_eq_zero.mp h'.symm

variable (π : g →ₗ[ℂ] g) (πₙ : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n g)
  (hπₙ : ∀ v : Fin n → g,
    πₙ (SymmetricPower.tprod ℂ v) = SymmetricPower.tprod ℂ (π ∘ v))

include hE hπₙ in
theorem projected_symbol_eq [Module.Finite ℂ g]
    (hπ : ∀ y x, B y (π x) = B (π y) x)
    (a b : Sym[ℂ]^n g) (he : ∀ X, diagonalValue (E a) (π X) = diagonalValue (E b) (π X)) :
    πₙ a = πₙ b := by
  have h (s t : Sym[ℂ]^n g) : E (πₙ s) t = E s (πₙ t) :=
    symmetricPower_pairing_projection B B π π hπ n E.toLinearMap E.toLinearMap hE hE
      πₙ πₙ hπₙ hπₙ s t
  apply E.injective
  apply symmetricPower_dual_eq_of_diagonal
  intro X
  rw [h,h,hπₙ]
  exact he X

end ClassicalFPP.ABPTV
