import AlgebraicFPP.CoverProjectionExact
import AlgebraicFPP.CoverCompactSquare
import ClassicalFPP.ZuckermanDerived
import SharedGK.RationalRepresentations.Reductivity
import SharedGK.Modules.Structure

/-! Right-derived Zuckerman functors on algebraic coverings. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour TauCeti.Comodule

attribute [local instance 100] LieRing.ofAssociativeRing
open Representations
variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
namespace AlgebraicCover
variable {P : GKCoordinates A g} [R : P.Presentation] {Q : GKCoordinates B h} [S : Q.Presentation]
  (F : AlgebraicCover P Q)
  {A' B' : Type} [CommRing A'] [HopfAlgebra ℂ A'] [CommRing B'] [HopfAlgebra ℂ B']
  {P' : GKCoordinates A' g} [R' : P'.Presentation]
  {Q' : GKCoordinates B' h} [S' : Q'.Presentation]
  (G : AlgebraicCover P' Q')
  (r : GKCoordinates.CompactRestriction P P')
  (s : GKCoordinates.CompactRestriction Q Q')
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B')]
  (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)
  (hc' : ∀ z : B', z*z = z → z = 0 ∨ z = 1)


/-- Descent commutes with all right-derived Zuckerman functors.
The two quotient groups may have different covering kernels. -/
def derived (hl : ∀ x, F.lie x = G.lie x)
    (hr : ∀ z, s.coordinate (F.coordinates z) = G.coordinates (r.coordinate z)) (n : ℕ) :
    zuckermanDerived S.preservesBracket S'.preservesBracket s.coordinate.toCoalgHom.toLinearMap n ⋙ F.projection hc ≅ G.projection hc' ⋙ zuckermanDerived R.preservesBracket R'.preservesBracket r.coordinate.toCoalgHom.toLinearMap n := by
  letI := enoughInjectives R'.preservesBracket
  letI := enoughInjectives S'.preservesBracket
  letI := F.projection_exact hc S.linearReductivity
  letI := G.projection_exact hc' S'.linearReductivity
  exact RightDerived.projectionIsoOfLeftAdjoints
    (restrictCompactZuckermanAdjunction r R.preservesBracket)
    (restrictCompactZuckermanAdjunction s S.preservesBracket)
    (F.adjunction hc) (G.adjunction hc') (F.compactSquare G r s hl hr) n

include hc hc' in
/-- The derived functor on the quotient embeds in that on the
cover when the input is pulled back. -/
theorem derived_embedding (hl : ∀ x, F.lie x = G.lie x)
    (hr : ∀ z, s.coordinate (F.coordinates z) = G.coordinates (r.coordinate z)) (n : ℕ)
    (X : Representations.{0} P') :
    ∃ i : F.pull ((zuckermanDerived R.preservesBracket R'.preservesBracket r.coordinate.toCoalgHom.toLinearMap n).obj X) ⟶ (zuckermanDerived S.preservesBracket S'.preservesBracket s.coordinate.toCoalgHom.toLinearMap n).obj (G.pull X),
      Function.Injective (linearMap i) := by
  letI := G.fullyFaithful.full
  letI := G.fullyFaithful.faithful
  let e : X ≅ (G.projection hc').obj (G.pull X) := asIso ((G.adjunction hc').unit.app X)
  let U := (zuckermanDerived S.preservesBracket S'.preservesBracket s.coordinate.toCoalgHom.toLinearMap n).obj (G.pull X)
  let d : (zuckermanDerived R.preservesBracket R'.preservesBracket r.coordinate.toCoalgHom.toLinearMap n).obj X ≅ (F.projection hc).obj U :=
    (zuckermanDerived R.preservesBracket R'.preservesBracket r.coordinate.toCoalgHom.toLinearMap n).mapIso e ≪≫ ((F.derived G r s hc hc' hl hr n).app (G.pull X)).symm
  exact ⟨F.pullFunctor.map d.hom ≫ (F.adjunction hc).counit.app U,
    (F.counit_injective hc U).comp (GK.injective (F.pullFunctor.map d.hom))⟩

end AlgebraicCover

end ClassicalFPP
