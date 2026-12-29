import SharedGK.Modules.Basic
import SharedGK.CompactFunctors.Compact

/-! The right adjoint of Bernstein induction is completed restriction. -/

noncomputable section
set_option quotPrecheck false

open CategoryTheory Langlands.HarishChandra ClassicalFPP ClassicalFPP.ABPTV
open scoped TensorProduct

namespace Langlands.RealCoveringGroups.HarishChandraPair.CompactMap

variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g} (r : J.CompactMap H)

local notation "A" => GK.heckeAlgebra H
local notation "B" => GK.heckeAlgebra J

local notation "R" => r.rightAction
local notation "mulA" => NonUnitalAlgHom.lmul ℂ A
local notation "e" => GK.compactIdempotent J

variable (Y : GK.{0} H)

/-- The smaller Hecke algebra acts by precomposition with right multiplication. -/
def coefficientAction :
    B →ₙₐ[ℂ] Module.End ℂ (BalancedTensor.intertwiners mulA Y.heckeAction) :=
  BalancedTensor.homAction R mulA Y.heckeAction r.rightAction_commute r.rightAction_mul

/-- The subspace fixed by all sufficiently large finite sums of compact projections. -/
abbrev completedCarrier := ↥(BalancedTensor.localVectors (r.coefficientAction Y) e)

def completedAction : B →ₙₐ[ℂ] Module.End ℂ (r.completedCarrier Y) :=
  BalancedTensor.localAction (r.coefficientAction Y) e (GK.idempotent_left J)

/-- Local unitality on the smaller algebra. -/
theorem completed_local (v : r.completedCarrier Y) :
    ∃ s, ∀ t, s ⊆ t → r.completedAction Y (e t) v = v :=
  BalancedTensor.localAction_localUnit (r.coefficientAction Y) e (GK.idempotent_left J) v

abbrev completedSpace : GK.{0} J :=
  GK.ofHeckeAction J (V := r.completedCarrier Y) (r.completedAction Y) (r.completed_local Y)

section

attribute [local irreducible] GK.heckeAction coefficientAction completedAction

/-- Inducing a locally unital Hecke action and taking intertwining maps
identifies the same space of linear operators. -/
private def inwardEquiv (X : GK.{0} J) {V : Type} [AddCommGroup V] [Module ℂ V]
    (a : B →ₙₐ[ℂ] Module.End ℂ V)
    (ha : ∀ v, ∃ s, ∀ t, s ⊆ t → a (e t) v = v) :
    BalancedTensor.intertwiners (X := X.V) (Y := V) X.heckeAction a ≃
      (X ⟶ GK.ofHeckeAction J a ha) :=
  (GK.heckeHomEquiv X (GK.ofHeckeAction J a ha) X.heckeAction a rfl
    (GK.heckeAction_ofHeckeAction J a ha)).symm

end

variable (X : GK.{0} J)

/-- Currying sends an equivariant map of the tensor product to a locally unital
family of equivariant maps of the regular module. -/
def curryHecke :
    BalancedTensor.intertwiners (X := r.bernsteinCarrier X) (Y := Y.V)
      (r.bernsteinAction X) Y.heckeAction ≃ₗ[ℂ]
    BalancedTensor.intertwiners (X := X.V) (Y := r.completedCarrier Y)
      X.heckeAction (r.completedAction Y) :=
  (BalancedTensor.tensorHomEquiv R (sourceAction X) mulA Y.heckeAction
    r.rightAction_commute r.rightAction_mul).trans
      (BalancedTensor.localHomEquiv (r.coefficientAction Y) e (GK.idempotent_left J)
        X.heckeAction X.heckeAction_local)

set_option maxHeartbeats 650000 in
/-- The bijection on morphisms of the shared category. -/
def bernsteinHom (X : GK.{0} J) (Y : GK.{0} H) :
    (r.bernstein.obj X ⟶ Y) ≃ (X ⟶ r.completedSpace Y) :=
  let outward := GK.heckeHomEquiv (r.bernsteinSpace X) Y _ _ (r.bernstein_heckeAction X) rfl
  let inward := inwardEquiv X (V := r.completedCarrier Y) (r.completedAction Y) (r.completed_local Y)
  outward.trans ((r.curryHecke Y X).toEquiv.trans inward)

set_option maxHeartbeats 650000 in
theorem bernsteinHom_apply (f : r.bernstein.obj X ⟶ Y) (x : X.V) (a : A) :
    (((GK.linear (r.bernsteinHom X Y f)) x).1).1 a =
      GK.linear f (r.bernsteinTmul X a x) := rfl

attribute [local irreducible] bernsteinHom

private theorem bernstein_precompose (X Y : GK.{0} J) (Z : GK.{0} H) (f : X ⟶ Y)
    (m : r.bernstein.obj Y ⟶ Z) :
    r.bernsteinHom X Z (r.bernstein.map f ≫ m) = f ≫ r.bernsteinHom Y Z m := by
  apply GK.hom_ext
  refine LinearMap.ext fun x ↦ Subtype.ext (Subtype.ext (LinearMap.ext fun a ↦ ?_))
  exact (r.bernsteinHom_apply Z X (r.bernstein.map f ≫ m) x a).trans
    ((congrArg (GK.linear m) (r.bernstein_map_tmul f a x)).trans
      (r.bernsteinHom_apply Z Y m (GK.linear f x) a).symm)

def completedRestriction : GK.{0} H ⥤ GK.{0} J :=
  Adjunction.rightAdjointOfEquiv r.bernsteinHom r.bernstein_precompose

def bernsteinAdjunction : r.bernstein ⊣ r.completedRestriction :=
  Adjunction.adjunctionOfEquivRight r.bernsteinHom r.bernstein_precompose

end Langlands.RealCoveringGroups.HarishChandraPair.CompactMap
