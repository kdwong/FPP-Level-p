import SharedGK.Modules.Basic
import SharedGK.CompactFunctors.Compact

/-! The regular bimodule of a locally unital Hecke algebra. -/
noncomputable section
set_option quotPrecheck false
open CategoryTheory WithConv
open scoped DirectSum TensorProduct

namespace ClassicalFPP.PairHecke

universe u

variable {C ι g : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hf : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  {P : GKCoordinates C g} (r : GKCoordinates.CompactRestriction P P)
  (hr : r.coordinate = BialgHom.id ℂ C)
  (h : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "A" => algebra D hD hf P h
local notation "R" => restrictionRightLinear D hD hf D hD hf r h h
local notation "π" => tensorQuotient D hD hf P h
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "B" => (CompactHecke.algebra D : Type _)

set_option maxHeartbeats 500000 in
include hr in
private theorem regular_right_tmul (u : U) (f : B) (x : A) :
    R (π (u ⊗ₜ[ℂ] f)) x = x * π (u ⊗ₜ[ℂ] f) := by
  have ep : CompactHecke.pullback r.coordinate.toCoalgHom (f : WithConv (C →ₗ[ℂ] ℂ)) = f := by
    rw [hr]
    rfl
  obtain ⟨s, hs⟩ := rightEnvelopingQuotient_eq_mul D hD hf P h u x
  obtain ⟨t, ht⟩ := f.property
  let e := CompactHecke.localUnit D hD (s ∪ t)
  have he : CompactHecke.rightMul D (f : WithConv (C →ₗ[ℂ] ℂ)) e = f := by
    apply Subtype.ext
    apply (CompactHecke.localUnit_spec D hD (s ∪ t) _ ?_).1
    exact fun i hi ↦ ht i fun hit ↦ hi (Finset.mem_union_right s hit)
  refine (restrictionRightLinear_tmul D hD hf D hD hf r h h u f x).trans ?_
  rw [ep, hs (s ∪ t) Finset.subset_union_left, rightCompactQuotient_left]
  exact congrArg (x * ·) ((rightCompactQuotient_tmul D hD hf P h _ u e).trans
    (congrArg (fun k : B ↦ π (u ⊗ₜ[ℂ] k)) he))

set_option maxHeartbeats 450000 in
include hr in
/-- At the identity homomorphism the right action is multiplication. -/
theorem regular_right (a x : A) : R a x = x * a := by
  have surj : Function.Surjective π :=
    (quotient_surjective D hD hf P h).comp (ofTensor_surjective D hD hf P h)
  obtain ⟨w, rfl⟩ := surj a
  have he : ((R).flip x).comp π = (LinearMap.mul ℂ A x).comp π :=
    TensorProduct.ext (LinearMap.ext fun u ↦ LinearMap.ext fun f ↦
      regular_right_tmul D hD hf r hr h u f x)
  exact LinearMap.congr_fun he w

end ClassicalFPP.PairHecke

open Langlands.HarishChandra ClassicalFPP ClassicalFPP.ABPTV
namespace Langlands.RealCoveringGroups.HarishChandraPair.CompactMap

variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} (r : H.CompactMap H)
  (hr : r.coordinate = BialgHom.id ℂ H.group.Coord) (X : GK.{0} H)

local notation "D" => GK.blocks H
local notation "A" => GK.heckeAlgebra H
local notation "R" => r.rightAction
local notation "a" => sourceAction X
local instance regularIndices : DecidableEq (D).Index := (D).decidable

include hr in
theorem rightAction_regular (k x : A) : R k x = x * k :=
  PairHecke.regular_right (D).summand (D).internal (D).finite r.restriction hr
    (standardPresentation H).preservesBracket k x

/-- Evaluation on the regular bimodule is the action on pure tensors. -/
def regularEvaluation (hr : r.coordinate = BialgHom.id ℂ H.group.Coord) (X : GK.{0} H) :
    (r.bernsteinSpace X).V →ₗ[ℂ] X.V :=
  BalancedTensor.lift R (sourceAction X) (sourceAction X) (fun m k v ↦ by
    rw [r.rightAction_regular hr]
    exact LinearMap.congr_fun (map_mul X.heckeAction m k) v)

local notation "E" => r.regularEvaluation hr X

set_option maxHeartbeats 640000 in
private theorem regularEvaluation_bijective : Function.Bijective E := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨s, hs⟩ := r.bernstein_localUnit X z
    let e := GK.compactIdempotent H s
    let f := r.bernsteinTmul X e
    have he : r.bernsteinAction X e = f.comp E := by
      apply BalancedTensor.hom_ext R a
      intro k v
      change r.bernsteinTmul X (e * k) v = r.bernsteinTmul X e ((a) k v)
      rw [← r.rightAction_regular hr k e]
      exact BalancedTensor.mk_balance R a e k v
    exact (hs s (Finset.Subset.refl s)).symm.trans
      ((LinearMap.congr_fun he z).trans ((congrArg f hz).trans (map_zero f)))
  · intro y
    obtain ⟨s, hs⟩ := X.heckeAction_local y
    exact ⟨r.bernsteinTmul X (GK.compactIdempotent H s) y, hs s (Finset.Subset.refl s)⟩

set_option maxHeartbeats 510000 in
private def regularMap (hr : r.coordinate = BialgHom.id ℂ H.group.Coord) (X : GK.{0} H) :
    r.bernsteinSpace X ⟶ X := by
  apply GK.ofHeckeLinear (r.regularEvaluation hr X)
  intro k v
  rw [r.bernstein_heckeAction]
  suffices hmap : (r.regularEvaluation hr X).comp (r.bernsteinAction X k) =
      (X.heckeAction k).comp (r.regularEvaluation hr X) from LinearMap.congr_fun hmap v
  apply BalancedTensor.hom_ext R (sourceAction X)
  intro m v
  exact LinearMap.congr_fun (map_mul X.heckeAction k m) v

/-- The identity compact homomorphism induces the identity functor. -/
def regularBernsteinIso (hr : r.coordinate = BialgHom.id ℂ H.group.Coord) :
    r.bernstein ≅ 𝟭 (GK.{0} H) := by
  refine NatIso.ofComponents (fun Y ↦ GK.isoOfLinearEquiv
    (LinearEquiv.ofBijective (r.regularEvaluation hr Y) (r.regularEvaluation_bijective hr Y))
    (GK.group (r.regularMap hr Y)) (GK.lie (r.regularMap hr Y))) ?_
  intro Y Z f
  apply GK.hom_ext
  apply BalancedTensor.hom_ext R (sourceAction Y)
  intro k v
  exact (GK.hecke_intertwines f k v).symm

end Langlands.RealCoveringGroups.HarishChandraPair.CompactMap
