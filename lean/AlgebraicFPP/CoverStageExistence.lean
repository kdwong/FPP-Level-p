import AlgebraicFPP.InductionCoverOfCompact
import AlgebraicFPP.ConnectedSubpair

/-! Lifting an induction stage to a prescribed closed compact subgroup. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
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
  {D : Type} [CommRing D] [HopfAlgebra ℂ D] (I : InductionStage P D)
  {E : Type} [CommRing E] [HopfAlgebra ℂ E]

open ABPTV CompactFactor

/-- Once the closed compact subgroup on the covering group has been
chosen, its parabolic is the inverse image of the original one. -/
theorem exists_stage [Algebra.FiniteType ℂ B] (r : B →ₐc[ℂ] E)
    (hr : Function.Surjective r) (hs : AlgebraicPointsSeparate E)
    (hred : IsLinearlyReductive.{0} E) (hc : ∀ z : E, z*z = z → z = 0 ∨ z = 1)
    (s : D →ₐc[ℂ] E) (he : s.comp I.compact.coordinate = r.comp F.coordinates) :
    ∃ J : InductionStage Q E, J.compact.coordinate = r ∧
      ∀ x, x ∈ J.parabolic ↔ F.lie x ∈ I.parabolic := by
  letI := S.pair.finite
  let T := compactPullback Q r
  letI U : T.Presentation := compactPullbackPresentation Q r S hr hs hred
  let k := compactPullbackMap Q r
  let p := I.parabolic.comap F.lie.toLieHom
  have hi (X : AlgebraicGroupLieAlgebra ℂ E) : T.inclusion X ∈ p := by
    have ha : F.lie (T.inclusion X) = I.ambientPair.inclusion (coordinateTangentMap s X) :=
      compactSquare_transport_inclusion P Q F.coordinates F.lie.toLieHom F.inclusion
        I.compact k s he X
    change F.lie (T.inclusion X) ∈ I.parabolic
    rw [ha]
    rw [← I.parabolic_inclusion,LieHom.comp_apply]
    exact (I.parabolicPair.inclusion _).property
  obtain ⟨R',⟨V⟩,hv⟩ := connected_subpair T p hs hc hi
  letI : R'.Presentation := V
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ E) :=
    FiniteDimensional.of_injective T.inclusion.toLinearMap U.injective
  have hp : p.incl.comp R'.inclusion = T.inclusion := DFunLike.ext _ _ hv
  let J : InductionStage Q E :=
    { parabolic := p
      ambientPair := T
      compact := k
      parabolicPair := R'
      parabolic_inclusion := hp
      parabolic_adjoint := GKCoordinates.inclusion_adjoint R' T hc p.incl hp }
  exact ⟨J,rfl,fun _ ↦ Iff.rfl⟩

/-- A compact square and agreement of the parabolic Lie algebras
give the two further coverings, over the compact subgroup. -/
theorem stage_cover (J : InductionStage Q E) (s : D →ₐc[ℂ] E) (hi : Function.Injective s)
    (he : s.comp I.compact.coordinate = J.compact.coordinate.comp F.coordinates)
    (hp : ∀ x, x ∈ J.parabolic ↔ F.lie x ∈ I.parabolic)
    (hc : ∀ z : E, z*z = z → z = 0 ∨ z = 1) :
    ∃ b : StageCover I J, b.F = F := by
  have hm : J.parabolic.map F.lie.toLieHom = I.parabolic := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (hp x).mp hx
    intro x hx
    obtain ⟨y,rfl⟩ := F.lie.surjective x
    exact ⟨y,(hp y).mpr hx,rfl⟩
  exact ⟨StageCover.ofCompact I J F s hi he hm hc,rfl⟩

end AlgebraicCover

end ClassicalFPP
