import AlgebraicFPP.CompactIndexRestriction
import AlgebraicFPP.CompactNegativeIndex
import AlgebraicFPP.Coordinates
import AlgebraicFPP.CompactRealization
import ClassicalFPP.RealPointHermitianAlgebraic
import ClassicalFPP.RationalCompactForms
import SharedGK.Subquotients.JointIsotypic

noncomputable section
open Representation Langlands.RealCoveringGroups WithConv
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 350000
namespace ClassicalFPP.SectionNine
open RationalComodule

open ABPTV Langlands.HarishChandra
variable {A l : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) l} {R : P.Presentation}
    {Γ : PairConjugation P} {J : HC.{0} R.pair} (K : CompactRealization A)

include K in
/-- For an algebraic Harish-Chandra module the negative index on
a compact multiplicity space is nonzero exactly when the associated
rational isotypic component contains a negative vector. -/
theorem compact_type_negative_index
    (hΓ : Γ.coordinate = CoordinateConjugation.complexification A)
    (H : (inCoordinates (P := P) R J).InvariantHermitianForm Γ) (τ : CompactType A) :
    NegativeIndexAtLeast H.toForm J.obj.compactAction (R.action τ.action) 1 ↔
    ∃ v ∈ τ.isotypic (inCoordinates R J).coaction, (H.toForm v v).re < 0 := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  let ε := K.complexPoints
  let ρ := (inCoordinates (P := P) R J).coaction
  let δ := (pointRepresentation τ.action).comp ε
  let ξ := (pointRepresentation ρ).comp ε
  have hs : SeparatingPointFamily fun k ↦ (R.pointsEquiv.toMonoidHom k).ofConv := by
    intro a b he
    apply R.separates a b
    intro p
    obtain ⟨k,rfl⟩ := R.point_surjective p
    exact he k
  have he : SeparatingPointFamily fun k ↦ (ε k).ofConv := K.separating
  letI : IsIrreducible δ := restriction_irreducible ε he τ.action τ.simple
  have inv (k : K.K) (v w) : H.toForm (ξ k v) (ξ k w) = H.toForm v w := by
    have hr : Γ.coordinate.point (ε k) = ε k := by
      rw [hΓ]
      exact complexificationConjugation_fixed_realPoint (K.point k).ofConv
    have h := H.compactInvariant (ε k) v w
    rw [hr] at h
    exact h
  obtain ⟨p,hp,hi,hpos⟩ := exists_positive_invariant_form_of_compactPoints ε K.regular τ.action
  have hx : isotypic δ ξ = τ.isotypic ρ :=
    (restriction_isotypic ε he τ.action ρ).trans (τ.evaluation_range ρ)
  rw [← inCoordinates_compact R J,R.action_eq_points,R.action_eq_points,
    negative_index_restrict R.pointsEquiv.toMonoidHom ε hs he]
  rw [← hx]
  exact negative_index_iff_vector p hp hpos hi H.toForm inv

end ClassicalFPP.SectionNine
