import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneTensorExtension
import AlgebraicFPP.PlaneOrientationFull

/-! Differentiation of an equivariant map on a compact subgroup. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]


namespace ParityTensor

variable {C : Type} [CommRing C] [HopfAlgebra ℂ C]
    (w : A →ₐc[ℂ] C) (b : B →ₐc[ℂ] C) (hs : AlgebraicPointsSeparate C)
    (Y : Representations.{0} P) (X : Representations.{0} M)
local notation "pt" f:arg => pointPullback (F := ℂ) f
local notation "G" D:arg => WithConv (D →ₐ[ℂ] ℂ)
open TauCeti.Comodule

include hs in
theorem along_points (f : X.V →ₗ[ℂ] Y.V)
    (hf : ∀ c : G C, ∀ x, f (atPoint ((pt b) c).ofConv X.coaction x) =
      atPoint ((pt w) c).ofConv Y.coaction (f x))
    (z : AlgebraicGroupLieAlgebra ℂ C) (x : X.V) :
    f (X.action (M.inclusion (coordinateTangentMap b z)) x) =
      Y.action (P.inclusion (coordinateTangentMap w z)) (f x) := by
  let _ := X.coaction
  let _ := Y.coaction
  let c := corestrictRationalComodule b.toCoalgHom X.coaction
  let d := corestrictRationalComodule w.toCoalgHom Y.coaction
  let _ := c
  let _ := d
  have h : ∀ u : C →ₐ[ℂ] ℂ, ∀ x, f (atPoint u c x) = atPoint u d (f x) := by
    intro u x
    rw [pairCoordinate_corestrict_atPoint,pairCoordinate_corestrict_atPoint]
    exact hf (WithConv.toConv u) x
  let F : TauCeti.Comodule.Hom ℂ C X.V Y.V :=
    ⟨f,colinear_of_separatingPoints _ hs (c := c) (d := d) f h⟩
  have ht := (differential_natural z F x).symm
  rw [X.differential,Y.differential]
  change f (LinearMap.tensorComponent (tangentFunctional B _) (X.coaction.coact x)) =
    LinearMap.tensorComponent (tangentFunctional A _) (Y.coaction.coact (f x))
  rw [coordinateTangentMap_functional,coordinateTangentMap_functional]
  exact (congrArg f (corestrict_coactComponent b.toCoalgHom X.coaction (tangentFunctional C z) x).symm).trans
    (ht.trans (corestrict_coactComponent w.toCoalgHom Y.coaction (tangentFunctional C z) (f x)))

variable {W : Type} [AddCommGroup W] [Module ℂ W]
include hs in
theorem along_positive (f : X.V →ₗ[ℂ] Y.V ⊗[ℂ] W)
    (hf : ∀ c : G C, ∀ x, f (atPoint ((pt b) c).ofConv X.coaction x) =
      (atPoint ((pt w) c).ofConv Y.coaction).rTensor W (f x))
    (z : AlgebraicGroupLieAlgebra ℂ C) (x : X.V) :
    f (X.action (M.inclusion (coordinateTangentMap b z)) x) =
      (Y.action (P.inclusion (coordinateTangentMap w z))).rTensor W (f x) := by
  apply sub_eq_zero.mp
  let a := Module.Free.chooseBasis ℂ W
  obtain ⟨s,he⟩ := finite_columns a (f (X.action (M.inclusion (coordinateTangentMap b z)) x) -
      (Y.action (P.inclusion (coordinateTangentMap w z))).rTensor W (f x))
  rw [← he s (Finset.Subset.refl _)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have ht := along_points w b hs Y X ((LinearMap.tensorComponent (a.coord k)).comp f)
    (fun u v ↦ by simp only [LinearMap.comp_apply,hf,LinearMap.rTensor,
      LinearMap.tensorComponent_map,LinearMap.comp_id]) z x
  simp only [map_sub,LinearMap.rTensor,LinearMap.tensorComponent_map,LinearMap.comp_id]
  simp only [LinearMap.comp_apply] at ht
  rw [ht,sub_self,TensorProduct.zero_tmul]

#print axioms along_positive
end ParityTensor
end ClassicalFPP.SectionSeven
