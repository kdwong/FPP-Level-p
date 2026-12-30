import AlgebraicFPP.Symplectic.ConjugatePairAction

/-! Scalar actions of conjugate representations. -/

noncomputable section
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped ComplexConjugate TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {B g h : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates B g} {Q : GKCoordinates B h}
  {γ : CoordinateConjugation B}


open Module
namespace PairAntiEquiv
variable [R : P.Presentation] [S : Q.Presentation] (E : PairAntiEquiv P Q γ)
    (X : Representations.{u} P)

theorem dimension_one (hd : Module.finrank ℂ X.V = 1) :
    Module.finrank ℂ (E.obj X).V = 1 := by
  obtain ⟨v,hv,h⟩ := finrank_eq_one_iff'.mp hd
  let e := (E.iso X).e
  refine finrank_eq_one_iff'.mpr ⟨e v,?_,?_⟩
  · exact fun he ↦ hv (e.injective (he.trans (map_zero e).symm))
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  obtain ⟨a,rfl⟩ := h x
  exact ⟨conj a,(map_smulₛₗ e a v).symm⟩

theorem lie_scalar (z : g) (a : ℂ) (h : ∀ v, X.action z v = a • v)
    (v : (E.obj X).V) : (E.obj X).action (E.lie z) v = conj a • v := by
  obtain ⟨v,rfl⟩ := (E.iso X).e.surjective v
  rw [← (E.iso X).lie,h,map_smulₛₗ]

theorem point_scalar (k : WithConv (B →ₐ[ℂ] ℂ)) (a : ℂ)
    (h : ∀ v, atPoint (γ.point k).ofConv X.coaction v = a • v)
    (v : (E.obj X).V) : atPoint k.ofConv (E.obj X).coaction v = conj a • v := by
  obtain ⟨v,rfl⟩ := (E.iso X).e.surjective v
  change atPoint k.ofConv (E.obj X).coaction (ConjugateSpace.of X.V v) =
    conj a • ConjugateSpace.of X.V v
  rw [E.coaction]
  have he := conjugateCoaction_atPoint γ X.coaction S.separates k v
  rw [h,map_smulₛₗ] at he
  exact he

end PairAntiEquiv
end ClassicalFPP
