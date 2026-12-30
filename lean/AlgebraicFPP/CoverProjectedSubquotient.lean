import AlgebraicFPP.CoverProjectedQuotient

/-! Descent of a prescribed subquotient along a connected cover. -/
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
/-- A subquotient that descends is already a subquotient of the
part of the source that descends. -/
theorem project_subquotient (Y : Representations.{0} Q) (U : Representations.{0} P)
    (h : Representations.IsSubquotient (F.pull U) Y) :
    Representations.IsSubquotient U ((F.projection hc).obj Y) := by
  obtain ⟨V,i,q,hi,hq⟩ := h
  obtain ⟨p,hp⟩ := F.project_quotient hc V U q hq
  letI : (F.projection hc).IsRightAdjoint := (F.adjunction hc).isRightAdjoint
  haveI : Mono i := GK.mono_of_injective i hi
  exact ⟨_,(F.projection hc).map i,p,GK.injective _,hp⟩

end AlgebraicCover

end ClassicalFPP
