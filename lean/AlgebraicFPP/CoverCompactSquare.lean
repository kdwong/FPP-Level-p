import AlgebraicFPP.AlgebraicCover

/-! Compatibility of a covering square with compact restriction. -/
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
  {A' B' : Type} [CommRing A'] [HopfAlgebra ℂ A'] [CommRing B'] [HopfAlgebra ℂ B']
  {P' : GKCoordinates A' g} [R' : P'.Presentation]
  {Q' : GKCoordinates B' h} [S' : Q'.Presentation]
  (G : AlgebraicCover P' Q')
  (r : GKCoordinates.CompactRestriction P P')
  (s : GKCoordinates.CompactRestriction Q Q')
  (hl : ∀ x, F.lie x = G.lie x)
  (hr : ∀ z, s.coordinate (F.coordinates z) = G.coordinates (r.coordinate z))

include hr in
theorem compact_square_coaction (X : Representations.{0} P) :
    (restrictCompact s (F.pull X)).coaction = (G.pull (restrictCompact r X)).coaction := by
  rw [restrictCompact_corestrict,G.pull_coaction (restrictCompact r X),
    F.pull_coaction X,restrictCompact_corestrict]
  have he : s.coordinate.toCoalgHom.toLinearMap.comp F.coordinates.toCoalgHom.toLinearMap =
      G.coordinates.toCoalgHom.toLinearMap.comp r.coordinate.toCoalgHom.toLinearMap :=
    LinearMap.ext hr
  apply TauCeti.Comodule.ext
  apply LinearMap.ext
  intro v
  change TensorProduct.map LinearMap.id s.coordinate.toCoalgHom.toLinearMap
    (TensorProduct.map LinearMap.id F.coordinates.toCoalgHom.toLinearMap (X.coact v)) =
    TensorProduct.map LinearMap.id G.coordinates.toCoalgHom.toLinearMap
      (TensorProduct.map LinearMap.id r.coordinate.toCoalgHom.toLinearMap (X.coact v))
  rw [TensorProduct.map_map,TensorProduct.map_map,he]

include hl hr in
theorem compact_square_intertwines (X : Representations.{0} P) :
    (restrictCompact s (F.pull X)).Intertwines (G.pull (restrictCompact r X))
      (LinearMap.id : Module.End ℂ X.V) := by
  refine ⟨?_,?_⟩
  · intro x v
    change X.action (F.lie x) v = X.action (G.lie x) v
    rw [hl]
  unfold Representations.coact
  rw [F.compact_square_coaction G r s hr X,TensorProduct.map_id,
    LinearMap.id_comp,LinearMap.comp_id]

/-- Pullback and restriction to the two smaller compact groups commute. -/
def compactSquare (hl : ∀ x, F.lie x = G.lie x)
    (hr : ∀ z, s.coordinate (F.coordinates z) = G.coordinates (r.coordinate z)) :
    F.pullFunctor ⋙ restrictCompactFunctor s ≅ restrictCompactFunctor r ⋙ G.pullFunctor :=
  NatIso.ofComponents (fun X ↦ isoOfLinearEquiv (LinearEquiv.refl ℂ X.V)
    (F.compact_square_intertwines G r s hl hr X))
    (by intros; exact Representations.hom_ext rfl)

end AlgebraicCover

end ClassicalFPP
