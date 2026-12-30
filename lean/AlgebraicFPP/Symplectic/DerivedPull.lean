import AlgebraicFPP.Symplectic.DerivedInCoordinates

/-! Derived Zuckerman modules are preserved by an isomorphism of the
two algebraic pairs compatible with compact restriction. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionTen.Identifies
open RationalComodule SectionFour Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  {a : A ≃ₐc[ℂ] B} {j : h ≃ₗ⁅ℂ⁆ g}

variable (u : Identifies P Q a j) (hB : AlgebraicPointsSeparate B)

variable {A' B' : Type} [CommRing A'] [HopfAlgebra ℂ A']
  [CommRing B'] [HopfAlgebra ℂ B'] {P' : GKCoordinates A' g} [P'.Presentation] {Q' : GKCoordinates B' h} [Q'.Presentation]
  (r : GKCoordinates.CompactRestriction P P') (s : GKCoordinates.CompactRestriction Q Q')
  (b : A' ≃ₐc[ℂ] B') (he : b.toBialgHom.comp r.coordinate = s.coordinate.comp a.toBialgHom)


include he in
theorem pull_derived (v : Identifies P' Q' b j) (hB' : AlgebraicPointsSeparate B')
    {n : ℕ} {M : Representations.{0} P'} {Y : Representations.{0} P}
    (hY : IsDerivedZuckerman r.coordinate.toCoalgHom.toLinearMap n M Y) :
    IsDerivedZuckerman s.coordinate.toCoalgHom.toLinearMap n (v.pull hB' M) (u.pull hB Y) := by
  have hp := (inferInstance : P.Presentation).preservesBracket
  have hp' := (inferInstance : P'.Presentation).preservesBracket
  obtain ⟨i⟩ := isDerivedZuckerman_nonempty_iso hp hp' _ hY
  obtain ⟨I,J,e,hz,hd,hc⟩ :=
    u.derived_in_coordinates hB r s b he v hB' hp hp' n M _ (Iso.refl (v.pull hB' M))
  exact ⟨I,J,e,hz,hd,hc.of_iso ((u.equivalence hB).functor.mapIso i).symm⟩

end ClassicalFPP.SectionTen.Identifies
