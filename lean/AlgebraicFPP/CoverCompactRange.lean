import AlgebraicFPP.CoverDescendingPart

/-! The compact Lie algebra descends along a connected algebraic covering. -/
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
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hc : ∀ z : B, z*z = z → z = 0 ∨ z = 1)

include hc in
theorem compact_range (x : h) :
    F.lie x ∈ LinearMap.range P.inclusion.toLinearMap ↔
      x ∈ LinearMap.range Q.inclusion.toLinearMap := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨v,rfl⟩ := F.tangent_surjective hc t
    exact ⟨v,F.lie.injective ((F.inclusion v).trans ht)⟩
  rintro ⟨t,rfl⟩
  exact ⟨coordinateTangentMap F.coordinates t,(F.inclusion t).symm⟩

include hc in
theorem compact_compare {C l : Type} [CommRing C] [HopfAlgebra ℂ C]
    [LieRing l] [LieAlgebra ℂ l] {T : GKCoordinates C l} [T.Presentation]
    (G : AlgebraicCover T Q) (x : l) :
    F.lie (G.lie.symm x) ∈ LinearMap.range P.inclusion.toLinearMap ↔
      x ∈ LinearMap.range T.inclusion.toLinearMap := by
  rw [F.compact_range hc,← G.compact_range hc,G.lie.apply_symm_apply]

end AlgebraicCover

end ClassicalFPP
