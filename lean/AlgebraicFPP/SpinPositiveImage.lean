import AlgebraicFPP.Symplectic.PositiveImageInChambers
import AlgebraicFPP.SpinCompactCocycle
import AlgebraicFPP.SpinOrderedImage
import AlgebraicFPP.DeformationSelectedImage
import ClassicalFPP.SectionThreeAlgebraicForwardCocycle
import ClassicalFPP.CompactSemisimple
import ClassicalFPP.SectionSixCompactAction

/-! Positive images on the compact multiplicity spaces of the spin family. -/

noncomputable section
open CategoryTheory Representation Langlands.HarishChandra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 680000
set_option maxRecDepth 2300

namespace ClassicalFPP.SectionSeven.SignedOrder
open ClassicalFPP.SectionFour

variable {c : ℕ}
open ClassicalFPP.SectionSix
open private compactEquivOfPairIso from ClassicalFPP.SectionThreeAlgebraicForwardCocycle
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
  (K : ABPTV.CompactRealization A₀)
  {S : Ray → Grade c → Representations.{0} P} {μ τ : CompactType A₀}
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "κ" => K.complexPoints

/-- Multiplicity one identifies the positive image for all the compact
types simultaneously. The image may be given in any isomorphic realization
of the irreducible constituent containing the lowest type. -/
theorem compact_positive_image
    {t : Ray} {a b : Grade c} (J : HC.{0} R.pair) (hJ : Simple J)
    {O : Representations.{0} P} (hu : Representations.IsSubquotient (S t a) O)
    (hsub : Representations.IsSubquotient (ABPTV.inCoordinates R J) O)
    (ho : μ.Occurs (ABPTV.inCoordinates R J).coaction)
    (hm : letI := μ.action
          letI := O.coaction
          Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin μ.dim → ℂ) O.V) = 1)
    (f : S t a ⟶ S t b) (Y : Representations.{0} P)
    (eY : Representations.intertwinerImage f ≅ Y) (hirr : Y.IsIrreducible)
    (hocc : μ.Occurs Y.coaction)
    (D : CompactCoordinates (κ) (typeAt (κ) τ) S) :
    Nonempty (OrderedImage (typeAt (κ) τ) (compactAt (κ) (ABPTV.inCoordinates R J))
      (D.transition f)) := by
  have hq : Representations.IsSubquotient (Representations.intertwinerImage f) O := by
    obtain ⟨M,i,p,hi,hp⟩ := hu
    exact ⟨M,i,p ≫ Representations.intertwinerToImage f,hi,
      (Representations.intertwinerToImage_surjective f).comp hp⟩
  obtain ⟨e⟩ := Representations.nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    R.separates K.linearlyReductive
    hirr ((ABPTV.inCoordinates_simple R J).mp hJ) (hq.transport_target eY) hsub μ.action μ.simple.2 hocc ho hm
  let E := (Representations.intertwinerImageRestrictEquiv (κ) f).trans
    (compactEquivOfPairIso (κ) (eY ≪≫ e))
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  letI : IsSemisimpleRepresentation (compactAt (κ) (S t a)) :=
    restriction_semisimple_of_compactPoints (κ) K.regular (S t a).coaction
  exact ⟨{ V := (S t a).V
           W := (S t b).V
           ρ := compactAt (κ) (S t a)
           σ := compactAt (κ) (S t b)
           op := Representations.restrictMorphism (κ) f
           image := E
           source := D.identify t a
           target := D.identify t b
           commute := D.transition_commutes f }⟩

end ClassicalFPP.SectionSeven.SignedOrder
