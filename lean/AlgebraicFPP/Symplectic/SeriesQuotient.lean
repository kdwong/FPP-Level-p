import AlgebraicFPP.Symplectic.UnitaryInducingOrientations
import ClassicalFPP.PairCoordinateTransport
import ClassicalFPP.SectionFourRelativeLowestTypeCorrespondence

/-! Passing from a standard module to its irreducible subquotients. -/

noncomputable section
open CategoryTheory ClassicalFPP.RationalComodule ClassicalFPP.Representations
open scoped TensorProduct
set_option maxHeartbeats 520000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

universe u
variable {B C g h : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (P : GKCoordinates B g) (Q : GKCoordinates C h)
  (φ : B →ₐc[ℂ] C) (j : h →ₗ⁅ℂ⁆ g)

variable
  (hinc : ∀ D : AlgebraicGroupLieAlgebra ℂ C,
    j (Q.inclusion D) = P.inclusion (coordinateTangentMap φ D))
  (hadj : ∀ (k : C →ₐ[ℂ] ℂ) (z : h),
    j (atPoint k Q.adjoint z) = atPoint (k.comp φ.toAlgHom) P.adjoint (j z))
  (hC : AlgebraicPointsSeparate C)

variable [R : P.Presentation] [S : Q.Presentation]

theorem coordinate_subquotient {X Y : Representations.{u} P} (hs : IsSubquotient X Y) :
    IsSubquotient (pairCoordinateTransport P Q φ j hinc hadj hC X)
      (pairCoordinateTransport P Q φ j hinc hadj hC Y) := by
  let H := pairCoordinateTransportFunctor P Q φ j hinc hadj hC
  obtain ⟨N,i,q,hi,hq⟩ := hs
  exact ⟨H.obj N,H.map i,H.map q,hi,hq⟩

end ClassicalFPP.SectionFour

namespace ClassicalFPP.UnitaryMatrixCoordinates

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q}

/-- The whole cohomologically induced principal series in the indicated degree. -/
def FullSeries (C : UnitaryMatrixCoordinates F) (d : UnitaryBlockDatum p q)
    (X : Representations.{0} P) : Prop :=
  ∃ (B D : Type) (hB : CommRing B) (hD : CommRing D)
    (hBH : @HopfAlgebra ℂ B _ hB.toSemiring) (hDH : @HopfAlgebra ℂ D _ hD.toSemiring),
    letI := hB
    letI := hD
    letI := hBH
    letI := hDH
    ∃ Q : C.BlockInductionCoordinates d B D, ∃ Z, Q.IsPrincipalSeries Z ∧ Q.IsCohomologicallyInduced Z X

theorem FullSeries.constituent {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
    {X Y : Representations.{0} P} (h : C.FullSeries d Y) (hs : IsSubquotient X Y) :
    C.InInducedSeries d X := by
  obtain ⟨B,D,hB,hD,hBH,hDH,Q,Z,hZ,hY⟩ := h
  letI := hB
  letI := hD
  letI := hBH
  letI := hDH
  obtain ⟨N,i,q,hi,hq⟩ := hs
  exact ⟨B,D,hB,hD,hBH,hDH,Q,Z,Y,N,linearMap i,linearMap q,hZ,hY,
    morphism_intertwines i,morphism_intertwines q,hi,hq⟩

end ClassicalFPP.UnitaryMatrixCoordinates
