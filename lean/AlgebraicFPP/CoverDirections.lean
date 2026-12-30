import AlgebraicFPP.CoverDescendingPart
import AlgebraicFPP.ParabolicInductionStage

/-! Compact directions of a parabolic on the covering pair. -/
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

/-- Compact tangent directions lying over the compact part of the
parabolic. -/
def directions : Submodule ℂ (AlgebraicGroupLieAlgebra ℂ B) :=
  (LinearMap.range (coordinateTangentMap I.compact.coordinate).toLinearMap).comap
    (coordinateTangentMap F.coordinates).toLinearMap

theorem compact_tangent (Y : AlgebraicGroupLieAlgebra ℂ D) :
    P.inclusion (coordinateTangentMap I.compact.coordinate Y) = I.ambientPair.inclusion Y := by
  have h : coordinateTangentMap I.compact.coordinate Y = I.compact.tangent Y := by
    apply tangentFunctional_injective
    exact (coordinateTangentMap_functional I.compact.coordinate Y).trans (I.compact.tangent_eq Y)
  rw [h]
  exact DFunLike.congr_fun I.compact.inclusion_eq.symm Y

theorem directions_iff (X : AlgebraicGroupLieAlgebra ℂ B) :
    X ∈ F.directions I ↔
      F.lie (Q.inclusion X) ∈ LinearMap.range I.ambientPair.inclusion.toLinearMap := by
  rw [F.inclusion]
  constructor
  · rintro ⟨Y,hY⟩
    exact ⟨Y,(compact_tangent I Y).symm.trans (congrArg P.inclusion hY)⟩
  rintro ⟨Y,hY⟩
  exact ⟨Y,R.injective ((compact_tangent I Y).trans hY)⟩

theorem directions_onto [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1) (Y : AlgebraicGroupLieAlgebra ℂ D) :
    ∃ X ∈ F.directions I, coordinateTangentMap F.coordinates X =
      coordinateTangentMap I.compact.coordinate Y := by
  obtain ⟨X,hX⟩ := F.tangent_surjective hc (coordinateTangentMap I.compact.coordinate Y)
  exact ⟨X,⟨Y,hX.symm⟩,hX⟩

end AlgebraicCover

end ClassicalFPP
