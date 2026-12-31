import SharedGK.Modules.Basic
import AlgebraicFPP.SpinPositiveImage
import AlgebraicFPP.Symplectic.ImageThrough
import AlgebraicFPP.OrientedStandardImage
import AlgebraicFPP.RestrictedLongImage

/-! In the exceptional case of §7 the ordered standard module need
not be isomorphic to the module in block order. Factorization through
the latter suffices to identify the selected positive image. -/

noncomputable section
open CategoryTheory Representation Langlands.HarishChandra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 680000
set_option maxRecDepth 2300
set_option Elab.async false

namespace ClassicalFPP.SectionSeven.SignedOrder
open SectionSix Representations

attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) (ℂ ⊗[ℝ] g)} [R : P.Presentation]
  (K : ABPTV.CompactRealization A)
  {c : ℕ} {M : Ray → Grade c → Representations.{0} P} {μ τ : CompactType A}
local notation "κ" => K.complexPoints

/-- The restricted long intertwiner has image isomorphic to the
distinguished constituent of the intermediate representation.
Only the multiplicity in that intermediate representation is used. -/
theorem orderedImage_through {t : Ray} {d u : Grade c}
    {J O V : Representations.{0} P} (hJ : J.IsIrreducible)
    (hsub : IsSubquotient J O) (ho : μ.Occurs J.coaction)
    (hm : letI := μ.action
          let := O.coaction
          Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin μ.dim → ℂ) O.V) = 1)
    (i : V ⟶ M t d) (q : M t d ⟶ V) (h : i ≫ q = 𝟙 V)
    (f : M t d ⟶ M t u) (r : M t d ⟶ O) (b : O ⟶ M t u) (e : f = r ≫ b)
    (hs : (intertwinerImage (i ≫ f)).IsIrreducible)
    (hl : μ.Occurs (intertwinerImage (i ≫ f)).coaction)
    (D : CompactCoordinates (κ) (typeAt (κ) τ) M) :
    Nonempty (OrderedImage (typeAt (κ) τ) (compactAt (κ) J)
      ((D.transition f).comp (D.transition (q ≫ i)))) := by
  have hu := intertwinerImage_subquotient_of_factorization (i ≫ f) (i ≫ r) b
    (by rw [Category.assoc, ← e])
  obtain ⟨e₁⟩ := nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    R.separates K.linearlyReductive hs hJ hu hsub μ.action μ.simple.2 hl ho hm
  obtain ⟨e₀,_⟩ := projected_long_iso i q h f
  let a := (q ≫ i) ≫ f
  let E := (intertwinerImageRestrictEquiv (κ) a).trans (compactAtIso (κ) (e₀ ≪≫ e₁))
  let : MeasurableSpace K.K := borel K.K
  let : BorelSpace K.K := ⟨rfl⟩
  let : IsSemisimpleRepresentation (compactAt (κ) (M t d)) :=
    restriction_semisimple_of_compactPoints (κ) K.regular (M t d).coaction
  rw [← D.transition_comp]
  exact ⟨{ V := (M t d).V
           W := (M t u).V
           ρ := compactAt (κ) (M t d)
           σ := compactAt (κ) (M t u)
           op := restrictMorphism (κ) a
           image := E
           source := D.identify t d
           target := D.identify t u
           commute := D.transition_commutes a }⟩

#print axioms orderedImage_through
end ClassicalFPP.SectionSeven.SignedOrder
