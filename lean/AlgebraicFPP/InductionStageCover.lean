import AlgebraicFPP.ParabolicInductionStage
import AlgebraicFPP.AlgebraicCover

/-! Parabolic restriction and pullback along compatible coverings. -/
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

/-- A morphism of the ambient, restricted and parabolic pairs by coverings.
The two diagrams with restriction commute. -/
structure StageCover (I : InductionStage P A') (J : InductionStage Q B') where
  F : AlgebraicCover P Q
  G : AlgebraicCover I.ambientPair J.ambientPair
  H : AlgebraicCover I.parabolicPair J.parabolicPair
  ambient_lie : ∀ x, F.lie x = G.lie x
  compact : ∀ z, J.compact.coordinate (F.coordinates z) =
    G.coordinates (I.compact.coordinate z)
  parabolic_lie : ∀ x : J.parabolic, G.lie x.val = (H.lie x).val
  coordinate : H.coordinates = G.coordinates

namespace StageCover
variable {I : InductionStage P A'} {J : InductionStage Q B'} (b : StageCover I J)

theorem lie_square_coaction (X : Representations.{0} I.ambientPair) :
    (J.restriction.obj (b.G.pull X)).coaction =
      (b.H.pull (I.restriction.obj X)).coaction := by
  have e : (I.restriction.obj X).coaction = X.coaction :=
    inflate_coaction I.parabolic.incl I.parabolic_inclusion I.parabolic_adjoint X
  have d : (J.restriction.obj (b.G.pull X)).coaction = (b.G.pull X).coaction :=
    inflate_coaction J.parabolic.incl J.parabolic_inclusion J.parabolic_adjoint (b.G.pull X)
  exact (d.trans (b.G.pull_coaction X)).trans ((b.H.pull_coaction (I.restriction.obj X)).trans
    (congrArg₂ (fun (r : A' →ₐc[ℂ] B') (a : TauCeti.Comodule ℂ A' X.V) ↦
      corestrictRationalComodule r.toCoalgHom a) b.coordinate e)).symm

theorem lie_square_intertwines (X : Representations.{0} I.ambientPair) :
    (J.restriction.obj (b.G.pull X)).Intertwines (b.H.pull (I.restriction.obj X))
      (LinearMap.id : Module.End ℂ X.V) := by
  refine ⟨?_,?_⟩
  · intro x v
    change X.action (b.G.lie x.val) v = X.action (b.H.lie x).val v
    rw [b.parabolic_lie x]
  unfold Representations.coact
  rw [b.lie_square_coaction X,TensorProduct.map_id,LinearMap.id_comp,LinearMap.comp_id]

/-- Restriction to a parabolic commutes with pullback. -/
def lieSquare : b.G.pullFunctor ⋙ J.restriction ≅ I.restriction ⋙ b.H.pullFunctor :=
  NatIso.ofComponents (fun X ↦ isoOfLinearEquiv (LinearEquiv.refl ℂ X.V)
    (b.lie_square_intertwines X)) (by intros; exact Representations.hom_ext rfl)

end StageCover

end ClassicalFPP
