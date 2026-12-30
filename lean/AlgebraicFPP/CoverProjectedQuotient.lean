import AlgebraicFPP.CoverProjectionExact
import SharedGK.RationalRepresentations.Reductivity

/-! Quotients and scalar Lie actions on the descending summand. -/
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
/-- A quotient onto a module from the base induces a quotient
from the descending part. -/
theorem project_quotient (Y : Representations.{0} Q) (U : Representations.{0} P)
    (q : Y ⟶ F.pull U) (hq : Function.Surjective (linearMap q)) :
    ∃ p : (F.projection hc).obj Y ⟶ U, Function.Surjective (linearMap p) := by
  letI := F.fullyFaithful.full
  letI := F.fullyFaithful.faithful
  let e : U ≅ (F.projection hc).obj (F.pull U) := asIso ((F.adjunction hc).unit.app U)
  exact ⟨(F.projection hc).map q ≫ e.inv,
    (GK.surjective e.inv).comp (F.projection_surjective hc S.linearReductivity q hq)⟩

include hc in
/-- A scalar identity for a Lie action can be checked after passage
to a common cover, even for a module that only partly descends. -/
theorem project_scalar (Y : Representations.{0} Q) (x : h) (t : ℂ)
    (he : ∀ v, Y.action x v = t • v) (v : ((F.projection hc).obj Y).V) :
    ((F.projection hc).obj Y).action (F.lie x) v = t • v := by
  let V := (F.projection hc).obj Y
  let i : F.pull V ⟶ Y := (F.adjunction hc).counit.app Y
  have hi : Function.Injective (linearMap i) := F.counit_injective hc Y
  apply hi
  exact ((morphism_intertwines i).1 x v).trans
    ((he (linearMap i v)).trans ((linearMap i).map_smul t v).symm)

end AlgebraicCover

end ClassicalFPP
