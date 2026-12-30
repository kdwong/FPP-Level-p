import AlgebraicFPP.InductionCoverOfCompact
import AlgebraicFPP.Symplectic.CompactQuotientEquiv

/-! Identification of the compact subgroup for two parabolic realizations. -/
noncomputable section
open Langlands.HarishChandra CategoryTheory CategoryTheory.Limits Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [R : P.Presentation]
namespace InductionStage
variable {B' : Type} [CommRing B'] [HopfAlgebra ℂ B']
  (I : InductionStage P B) (J : InductionStage P B')

/-- Two realizations of the same compact quotient with the same
parabolic give a map of induction data over the identity of the
ambient pair. -/
theorem same_quotient_cover
    (h₁ : Function.Surjective I.compact.coordinate)
    (h₂ : Function.Surjective J.compact.coordinate)
    (hk : ∀ x, I.compact.coordinate x = 0 ↔ J.compact.coordinate x = 0)
    (hp : J.parabolic = I.parabolic)
    (hc : ∀ z : B', z*z = z → z = 0 ∨ z = 1) :
    ∃ b : StageCover I J, ∀ x : g, b.F.lie x = x := by
  obtain ⟨r,hr⟩ := compact_quotient_equiv I.compact.coordinate J.compact.coordinate h₁ h₂ hk
  let F : AlgebraicCover P P := {
    coordinates := BialgHom.id ℂ A
    injective := Function.injective_id
    points := R.separates
    lie := LieEquiv.refl
    inclusion := by intro t; rw [coordinateTangentMap_id]; rfl
    adjoint := fun _ _ ↦ rfl }
  have hs : r.toBialgHom.comp I.compact.coordinate = J.compact.coordinate.comp F.coordinates := by
    rw [hr]
    rfl
  have he : J.parabolic.map F.lie.toLieHom = I.parabolic := by
    rw [← hp]
    ext x
    change (∃ y ∈ J.parabolic, y = x) ↔ x ∈ J.parabolic
    simp
  exact ⟨StageCover.ofCompact I J F r.toBialgHom r.injective hs he hc,fun _ ↦ rfl⟩

end InductionStage

end ClassicalFPP
