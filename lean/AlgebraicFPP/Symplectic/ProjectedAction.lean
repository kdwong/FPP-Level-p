import ClassicalFPP.PairCoordinateTransport

/-! Restriction of a Harish-Chandra module along a simultaneous
projection of the compact coordinates and Lie algebra. -/
noncomputable section
open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 235000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

universe u

variable {B C g h : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (P : GKCoordinates B g) (Q : GKCoordinates C h)
  (φ : B →ₐc[ℂ] C) (j : h →ₗ⁅ℂ⁆ g)

variable [R : P.Presentation] [S : Q.Presentation]
  (hi : j.comp Q.inclusion = (coordinateRestrictedPair P φ).inclusion)
  (ha : (j.toLinearMap.rTensor C).comp Q.adjoint.coact =
    (coordinateRestrictedPair P φ).adjoint.coact.comp j.toLinearMap)

include hi in
private theorem projected_tangent (D : AlgebraicGroupLieAlgebra ℂ C) :
    j (Q.inclusion D) = P.inclusion (coordinateTangentMap φ D) :=
  congrArg (fun f : AlgebraicGroupLieAlgebra ℂ C →ₗ⁅ℂ⁆ g ↦ f D) hi

include ha in
private theorem projected_adjoint (k : C →ₐ[ℂ] ℂ) (x : h) :
    j (atPoint k Q.adjoint x) = atPoint (k.comp φ.toAlgHom) P.adjoint (j x) := by
  rw [← pairCoordinate_corestrict_atPoint]
  exact (atPoint_natural k (c := Q.adjoint)
    (d := corestrictRationalComodule φ.toCoalgHom P.adjoint) j.toLinearMap ha x).symm

/-- Both actions are pulled back to the same underlying vector space. -/
abbrev projectedModule (X : Representations.{u} P) : Representations.{u} Q :=
  pairCoordinateTransport P Q φ j (projected_tangent P Q φ j hi)
    (projected_adjoint P Q φ j ha) S.separates X

theorem projectedModule_coaction (X : Representations.{u} P) :
    (projectedModule P Q φ j hi ha X).coaction =
      corestrictRationalComodule φ.toCoalgHom X.coaction :=
  pairCoordinateTransport_coaction P Q φ j (projected_tangent P Q φ j hi)
    (projected_adjoint P Q φ j ha) S.separates X

theorem projectedModule_atPoint (X : Representations.{u} P) (k : C →ₐ[ℂ] ℂ) (v : X.V) :
    atPoint k (projectedModule P Q φ j hi ha X).coaction v =
      atPoint (k.comp φ.toAlgHom) X.coaction v := by
  rw [projectedModule_coaction]
  exact pairCoordinate_corestrict_atPoint φ X.coaction k v

end ClassicalFPP.SectionFour
