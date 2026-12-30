import SharedGK.CharacterTwists.CharacterData
import SharedGK.HeckeAlgebras.PairRestrictionData
import SharedGK.RationalRepresentations.SeparatingPoints

/-! Characters with trivial compact restriction. -/
noncomputable section
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g I : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]

theorem GKCoordinates.CompactRestriction.adjoint_at_point
    {P : GKCoordinates A g} {Q : GKCoordinates B g} (r : GKCoordinates.CompactRestriction P Q)
    (p : B →ₐ[ℂ] ℂ) (X : g) :
    atPoint p Q.adjoint X = atPoint (p.comp r.coordinate.toAlgHom) P.adjoint X := by
  change LinearMap.tensorComponent p.toLinearMap (Q.adjoint.coact X) = _
  rw [r.adjoint_eq,LinearMap.comp_apply,show r.coordinate.toCoalgHom.toLinearMap.lTensor g =
    TensorProduct.map (LinearMap.id : g →ₗ[ℂ] g) r.coordinate.toCoalgHom.toLinearMap from rfl,
    LinearMap.tensorComponent_map]
  rfl

/-- Invariance of the differential on a separating family and its vanishing
on the compact Lie algebra give a character with trivial compact value. -/
def PairCharacter.ofTrivialCompact (P : GKCoordinates B g) (p : I → B →ₐ[ℂ] ℂ)
    (hp : SeparatingPointFamily p) (d : g →ₗ⁅ℂ⁆ ℂ)
    (hi : ∀ i X, d (atPoint (p i) P.adjoint X) = d X)
    (ht : ∀ D, d (P.inclusion D) = 0) : PairCharacter P where
  value := 1
  differential := d
  adjoint X := by
    apply tensor_eq_of_separatingPoints p hp
    intro i
    change LinearMap.tensorComponent (p i).toLinearMap (TensorProduct.map d.toLinearMap (LinearMap.id : B →ₗ[ℂ] B)
      (P.adjoint.coact X)) = _
    rw [LinearMap.tensorComponent_map,LinearMap.comp_id,LinearMap.tensorComponent_tmul,
      AlgHom.toLinearMap_apply,map_one,one_smul]
    exact hi i X
  tangent D := by
    rw [ht]
    change 0 = Coalgebra.counit (R := ℂ) (D.val 1)
    rw [D.val.map_one_eq_zero,map_zero]

end ClassicalFPP
