import AlgebraicFPP.InvariantSectionSlots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymmetricPowerBilinearForm

/-! Restriction of infinitesimally invariant polynomials to a linear section meeting a regular orbit. -/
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
variable {g k : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing k] [LieAlgebra ℂ k]
  (j : k →ₗ⁅ℂ⁆ g) (p : Submodule ℂ g)
variable {W : Type*} [AddCommGroup W] [Module ℂ W] (φ : W →ₗ[ℂ] g)
  (hp : ∀ y, φ y ∈ p) (hs : ∀ Y : k, ∀ X ∈ p, ⁅j Y,X⁆ ∈ p)
  (w : W) (h : ∀ X ∈ p, ∃ y : W, ∃ A : k, X = φ y + ⁅j A,φ w⁆)
  {n : ℕ}
local notation "τ" => SymmetricPower.tprod ℂ
local notation "I" => Fin n
local notation "H" => φ w
variable [FiniteDimensional ℂ W]

theorem symmetric_zero_of_diagonal (f : Module.Dual ℂ (Sym[ℂ]^n g))
    (h : ∀ y, diagonalValue f (φ y) = 0) (x : I → g)
    (hx : ∀ i, x i ∈ LinearMap.range φ) : f (τ x) = 0 := by
  obtain ⟨A,hA,_⟩ := existsUnique_symmetricPower_map φ n
  have he : f.comp A = 0 := by
    apply symmetricPower_dual_eq_of_diagonal
    intro y
    rw [LinearMap.comp_apply,hA,LinearMap.zero_apply]
    exact h y
  choose y hy using hx
  have hxy : φ ∘ y = x := funext hy
  have ht := LinearMap.congr_fun he (τ y)
  rwa [LinearMap.comp_apply,hA,hxy,LinearMap.zero_apply] at ht

include hp hs h in
/-- Let H = φ w. If p is the sum of the image of φ and the tangent
space to the compact orbit of H, then two invariant homogeneous
polynomials agreeing on the image of φ agree on p. -/
theorem diagonal_eq_of_regular_section
    (f F : Module.Dual ℂ (Sym[ℂ]^n g))
    (hf : ∀ Z, InvariantAt f (j Z)) (hF : ∀ Z, InvariantAt F (j Z))
    (he : ∀ y, diagonalValue F (φ y) = diagonalValue f (φ y)) :
    ∀ X ∈ p, diagonalValue F X = diagonalValue f X := by
  have hi (Z : k) : InvariantAt (F-f) (j Z) := by
    intro x
    simp only [LinearMap.sub_apply,Finset.sum_sub_distrib,hF Z x,hf Z x,sub_self]
  have hr := symmetric_zero_of_diagonal φ (F-f) (fun y ↦ sub_eq_zero.mpr (he y))
  intro X hX
  exact sub_eq_zero.mp (vanish_on_regular_section j p φ hp hs w h (F-f) hi hr
    (fun _ ↦ X) (fun _ ↦ hX))

end ClassicalFPP.ABPTV
