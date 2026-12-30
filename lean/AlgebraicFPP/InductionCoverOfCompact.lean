import AlgebraicFPP.InductionStageCover
import AlgebraicFPP.ConnectedAlgebraicCover
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! Constructing a covering of induction stages from the underlying compact square. -/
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
variable {P : GKCoordinates A g} [R : P.Presentation] {Q : GKCoordinates B h} [S : Q.Presentation]
  {A' B' : Type} [CommRing A'] [HopfAlgebra ℂ A'] [CommRing B'] [HopfAlgebra ℂ B']
namespace StageCover
variable {I : InductionStage P A'} {J : InductionStage Q B'} (F : AlgebraicCover P Q)
  (r : A' →ₐc[ℂ] B') (hr : Function.Injective r)
  (hs : r.comp I.compact.coordinate = J.compact.coordinate.comp F.coordinates)
  (hp : J.parabolic.map F.lie.toLieHom = I.parabolic)

include hs in
/-- The map on the Lie subalgebras respects the compact differential. -/
theorem parabolic_inclusion (t : AlgebraicGroupLieAlgebra ℂ B') :
    F.lie.ofSubalgebras J.parabolic I.parabolic hp (J.parabolicPair.inclusion t) =
      I.parabolicPair.inclusion (coordinateTangentMap r t) := by
  apply Subtype.ext
  have he := compactSquare_transport_inclusion P Q F.coordinates F.lie.toLieHom
    F.inclusion I.compact J.compact r hs t
  exact (congrArg F.lie (DFunLike.congr_fun J.parabolic_inclusion t)).trans
    (he.trans (DFunLike.congr_fun I.parabolic_inclusion (coordinateTangentMap r t)).symm)

/-- Lifting the compact restriction square to the two parabolic
subpairs requires only the equality of parabolic Lie subalgebras. -/
def ofCompact (I : InductionStage P A') (J : InductionStage Q B')
    (F : AlgebraicCover P Q) (r : A' →ₐc[ℂ] B') (hr : Function.Injective r)
    (hs : r.comp I.compact.coordinate = J.compact.coordinate.comp F.coordinates)
    (hp : J.parabolic.map F.lie.toLieHom = I.parabolic)
    (hc : ∀ z : B', z*z = z → z = 0 ∨ z = 1) : StageCover I J := by
  let U := J.ambientPresentation
  letI := U.pair.finite
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B') :=
    FiniteDimensional.of_injective J.ambientPair.inclusion.toLinearMap U.injective
  let G := AlgebraicCover.ofConnected I.ambientPair J.ambientPair r hr hc F.lie
    (compactSquare_transport_inclusion P Q F.coordinates F.lie.toLieHom
      F.inclusion I.compact J.compact r hs)
  let H := AlgebraicCover.ofConnected I.parabolicPair J.parabolicPair r hr hc
    (F.lie.ofSubalgebras J.parabolic I.parabolic hp)
    (parabolic_inclusion (I := I) (J := J) F r hs hp)
  exact ⟨F,G,H,fun _ ↦ rfl,fun z ↦ DFunLike.congr_fun hs.symm z,fun _ ↦ rfl,rfl⟩

end StageCover

end ClassicalFPP
