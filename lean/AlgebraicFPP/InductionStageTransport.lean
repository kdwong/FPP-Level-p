import AlgebraicFPP.InductionStageSameQuotient
import AlgebraicFPP.InductionCoverComparison
import AlgebraicFPP.CoverLieEquivalence
import AlgebraicFPP.SubquotientTransport

/-! Subquotients under a change of coordinates of the inducing group. -/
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

/-- Changing the coordinates of the inducing compact subgroup
preserves every simple subquotient. For the normalized coefficient
only Lie equivariance of the specified linear isomorphism is needed. -/
theorem transport_subquotient (b : StageCover I J) (hb : ∀ x : g, b.F.lie x = x)
    (hc : ∀ z : A, z*z = z → z = 0 ∨ z = 1)
    (hc' : ∀ z : B', z*z = z → z = 0 ∨ z = 1)
    (n : ℕ) (U : Representations.{0} I.parabolicPair)
    (V : Representations.{0} J.parabolicPair) (e : U.V ≃ₗ[ℂ] V.V)
    (he : ∀ x : I.parabolic, ∀ y : J.parabolic, x.val = y.val →
      ∀ u, e (U.action x u) = V.action y (e u))
    {X : Representations.{0} P} (hs : Representations.IsSubquotient X (I.induced n U)) :
    Representations.IsSubquotient X (J.induced n V) := by
  letI := R.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    FiniteDimensional.of_injective P.inclusion.toLinearMap R.injective
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B') :=
    FiniteDimensional.of_injective J.ambientPair.inclusion.toLinearMap
      J.ambientPresentation.injective
  let Y := I.induced n U
  have hf : Y.Intertwines (b.F.pull Y) LinearMap.id := by
    apply intertwines_of_lie hc
    intro x v
    change Y.action x v = Y.action (b.F.lie x) v
    rw [hb]
  let f : Y ⟶ b.F.pull Y := ofMap LinearMap.id hf
  have hf' : Function.Injective (linearMap f) := Function.injective_id
  have ht : (b.H.pull U).Intertwines V e.toLinearMap := by
    apply intertwines_of_lie hc'
    intro x
    exact he _ x ((b.parabolic_lie x).symm.trans
      ((b.ambient_lie x.val).symm.trans (hb x.val)))
  let a : b.H.pull U ≅ V := isoOfLinearEquiv e ht
  let c := (J.derived n).mapIso (J.coinduction.mapIso a)
  obtain ⟨i,hi⟩ := b.induction_embedding hc hc' n U
  exact ((hs.of_embedding f hf').of_embedding i hi).of_isos (Iso.refl X) c

end InductionStage

end ClassicalFPP
