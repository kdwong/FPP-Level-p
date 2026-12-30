import ClassicalFPP.SectionTenPairIdentification
import SharedGK.Modules.Structure
import ClassicalFPP.ZuckermanProduct

/-! Derived compact restriction in a second choice of rational coordinates. -/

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
/-- The coordinate square on rational actions identifies the derived
functors in every degree. -/
def derivedSquare (v : Identifies P' Q' b j) (hB' : AlgebraicPointsSeparate B')
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hP' : EnvelopingCoaction.PreservesBracket P'.adjoint)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (hQ' : EnvelopingCoaction.PreservesBracket Q'.adjoint) (n : ℕ) :
    zuckermanDerived hP hP' r.coordinate.toCoalgHom.toLinearMap n ⋙
        (u.equivalence hB).functor ≅
      (v.equivalence hB').functor ⋙ zuckermanDerived hQ hQ' s.coordinate.toCoalgHom.toLinearMap n :=
  zuckermanDerivedIsoOfPairEquivalences r s (u.equivalence hB) (v.equivalence hB')
    (u.square hB r s b he v hB') hP hP' hQ hQ' n

private theorem realizes_derived (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (hQ' : EnvelopingCoaction.PreservesBracket Q'.adjoint)
    (f : B →ₗ[ℂ] B') (n : ℕ) (M : Representations.{0} Q') (Z : Representations.{0} Q)
    (e : Z ≅ (zuckermanDerived hQ hQ' f n).obj M) :
    IsDerivedZuckerman f n M Z := by
  obtain ⟨Y,hY⟩ := exists_derived_of_resolution.{0,0,0} (P := Q) (Q := Q') (M := M) hQ f
    (M.algebraicInjectiveResolution.{0,0,0} hQ') n
  obtain ⟨i⟩ := isDerivedZuckerman_nonempty_iso hQ hQ' f hY
  obtain ⟨I,J,l,hz,hd,hc⟩ := hY
  exact ⟨I,J,l,hz,hd,hc.of_iso (i ≪≫ e.symm)⟩

include he in
theorem derived_in_coordinates (v : Identifies P' Q' b j) (hB' : AlgebraicPointsSeparate B')
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hP' : EnvelopingCoaction.PreservesBracket P'.adjoint)
    (n : ℕ) (M : Representations.{0} P') (Z : Representations.{0} Q')
    (e : v.pull hB' M ≅ Z) :
    IsDerivedZuckerman s.coordinate.toCoalgHom.toLinearMap n Z
      (u.pull hB ((zuckermanDerived hP hP' r.coordinate.toCoalgHom.toLinearMap n).obj M)) := by
  have hQ := (inferInstance : Q.Presentation).preservesBracket
  have hQ' := (inferInstance : Q'.Presentation).preservesBracket
  exact realizes_derived hQ hQ' _ n Z _
    ((u.derivedSquare hB r s b he v hB' hP hP' hQ hQ' n).app M ≪≫
      (zuckermanDerived hQ hQ' s.coordinate.toCoalgHom.toLinearMap n).mapIso e)

end ClassicalFPP.SectionTen.Identifies
