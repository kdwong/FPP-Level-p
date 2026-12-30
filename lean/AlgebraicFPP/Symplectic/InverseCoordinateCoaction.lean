import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.CoordinateEquivCoaction

/-! The inverse equivalence carries the compact coaction by the inverse Hopf map. -/

noncomputable section
open CategoryTheory TauCeti.Comodule LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {B C g h : Type u} [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    (P : GKCoordinates B g) (Q : GKCoordinates C h) [P.Presentation] [Q.Presentation]
    (hC : AlgebraicPointsSeparate C) (a : B ≃ₐc[ℂ] C) (b : h ≃ₗ⁅ℂ⁆ g)
    (hi : ∀ t, b (Q.inclusion t) = P.inclusion (coordinateTangentMap a.toBialgHom t))
    (ha : ∀ (p : C →ₐ[ℂ] ℂ) (x : h),
      b (atPoint p Q.adjoint x) = atPoint (p.comp a.toAlgEquiv.toAlgHom) P.adjoint (b x))

theorem pairCoordinateEquivalenceOfIso_inverse_coaction (X : Representations.{u} Q) :
    ((pairCoordinateEquivalenceOfIso P Q hC a b hi ha).inverse.obj X).coaction =
      corestrictRationalComodule a.symm.toBialgHom.toCoalgHom X.coaction := by
  dsimp only [pairCoordinateEquivalenceOfIso, pairCoordinateTransportEquivalence,
    pairCoordinateTransportFunctor]
  rw [pairCoordinateTransport_coaction]

theorem coaction_square_of_eq {D V : Type u}
    [CommRing D] [HopfAlgebra ℂ D] [AddCommGroup V] [Module ℂ V]
    {c₁ c₂ : TauCeti.Comodule ℂ D V} (he : c₁ = c₂) :
    c₁.coact.comp LinearMap.id = (TensorProduct.map (LinearMap.id : Module.End ℂ V)
      (LinearMap.id : Module.End ℂ D)).comp c₂.coact := by
  rw [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id, he]

end ClassicalFPP.SectionFour
