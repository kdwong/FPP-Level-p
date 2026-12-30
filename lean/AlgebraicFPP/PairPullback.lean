import SharedGK.Modules.Basic
import SharedGK.Modules.Restriction
import ClassicalFPP.ProductCoordinateTangent

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

open CategoryTheory
attribute [local instance 100] LieRing.ofAssociativeRing
namespace ABPTV
variable {K J g l : Type} [Group K] [Group J] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]

/-- A homomorphism of algebraic Harish–Chandra pairs, specified by
its maps of Lie algebras and compact groups and the comorphism on
their coordinate rings. -/
structure PairHom (H : HarishChandraPair K g) (Q : HarishChandraPair J l) where
  hom : K →* J
  lie : g →ₗ⁅ℂ⁆ l
  coord : Q.group.Coord →ₐc[ℂ] H.group.Coord
  point (k : K) (b : Q.group.Coord) :
    H.group.point k (coord b) = Q.group.point (hom k) b
  embedding (X : H.group.Lie) :
    lie (H.embedding X) = Q.embedding (coordinateTangentMap coord X)
  adjoint (k : K) (x : g) :
    lie (H.adjoint k x) = Q.adjoint (hom k) (lie x)

namespace PairHom
variable {H : HarishChandraPair K g} {Q : HarishChandraPair J l} (r : PairHom H Q)

theorem restricted (X : GK.{0} Q) :
    IsGKModule H (X.compactAction.comp r.hom) (X.lieAction.comp r.lie) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro v
    obtain ⟨U,hv,hfin⟩ := X.isGK.1.1 v
    exact ⟨⟨U.toSubmodule, fun k ↦ U.apply_mem_toSubmodule (r.hom k)⟩,hv,hfin⟩
  · intro v f
    obtain ⟨b,hb⟩ := X.isGK.1.2 v f
    exact ⟨r.coord b,fun k ↦ (r.point k b).trans (hb (r.hom k))⟩
  · intro k x v
    change X.compactAction (r.hom k) (X.lieAction (r.lie x) v) =
      X.lieAction (r.lie (H.adjoint k x)) (X.compactAction (r.hom k) v)
    rw [r.adjoint]
    exact X.isGK.2.1 (r.hom k) (r.lie x) v
  · intro Y v f
    obtain ⟨b,hb,hd⟩ := X.isGK.2.2 (coordinateTangentMap r.coord Y) v f
    refine ⟨r.coord b,fun k ↦ (r.point k b).trans (hb (r.hom k)),?_⟩
    change H.group.tangent Y (r.coord b) = f (X.lieAction (r.lie (H.embedding Y)) v)
    rw [r.embedding,← hd]
    exact (LinearMap.congr_fun (coordinateTangentMap_functional r.coord Y) b).symm

/-- Restriction of the two actions along a homomorphism of pairs. -/
abbrev restrict : GK.{0} Q ⥤ GK.{0} H :=
  GK.pullback r.hom r.lie r.restricted

end PairHom
end ABPTV
end ClassicalFPP
