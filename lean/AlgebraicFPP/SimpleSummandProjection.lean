import AlgebraicFPP.Symplectic.LocalBicone

/-! Projection to a simple summand retaining a specified nonzero vector. -/
noncomputable section
open WithConv Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace Representations
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {Z : Representations.{0} P}
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A nonzero vector in a locally finite sum of irreducible
summands survives under a projection to one of those summands. -/
theorem LocallyFiniteSum.simple_projection (h : Z.LocallyFiniteSum)
    (v : Z.V) (hv : v ≠ 0) :
    ∃ (Y : Representations.{0} P) (f : Z ⟶ Y),
      Y.IsIrreducible ∧ linearMap f v ≠ 0 := by
  let φ := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v
  have he : φ 1 = v := one_smul ℂ v
  obtain ⟨m,U,b,e,hs,hb⟩ := h.fixes_map φ
  let E : (Z ⟶ Z) →+ Z.V :=
    { toFun := fun u ↦ linearMap u v
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have he' := LinearMap.congr_fun hb 1
  rw [LinearMap.comp_apply,he] at he'
  change E (∑ k, e.hom ≫ b.π k ≫ b.ι k ≫ e.inv) = v at he'
  rw [map_sum] at he'
  by_contra hn
  apply hv
  refine he'.symm.trans (Finset.sum_eq_zero ?_)
  intro k _
  have hz : linearMap (e.hom ≫ b.π k) v = 0 :=
    Classical.byContradiction fun hh ↦ hn ⟨U k,e.hom ≫ b.π k,hs k,hh⟩
  change linearMap (b.ι k ≫ e.inv) (linearMap (e.hom ≫ b.π k) v) = 0
  rw [hz,map_zero]

end Representations

end ClassicalFPP
