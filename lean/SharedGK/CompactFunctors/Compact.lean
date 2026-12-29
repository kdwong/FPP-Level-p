import SharedGK.Modules.Basic
import SharedGK.HeckeAlgebras.Hecke
import SharedGK.HeckeAlgebras.HeckeRightAction
import SharedGK.Resolutions.Resolutions
import Mathlib.CategoryTheory.Abelian.LeftDerived

/-! Bernstein induction by the balanced tensor product, on the joint actions. -/

noncomputable section
set_option quotPrecheck false

open CategoryTheory Langlands.HarishChandra ClassicalFPP ClassicalFPP.ABPTV
open scoped TensorProduct

namespace Langlands.RealCoveringGroups.HarishChandraPair.CompactMap

variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g} (r : J.CompactMap H)

local notation "A" => GK.heckeAlgebra H
local notation "B" => GK.heckeAlgebra J

local notation "D" => GK.blocks H
local notation "S" => GK.blocks J
local instance ambientIndices : DecidableEq (D).Index := (D).decidable
local instance subgroupIndices : DecidableEq (S).Index := (S).decidable

/-- The right action associated to the homomorphism of compact groups. -/
abbrev rightAction : B →ₗ[ℂ] Module.End ℂ A :=
  PairHecke.restrictionRightLinear (D).summand (D).internal (D).finite
    (S).summand (S).internal (S).finite r.restriction
    (standardPresentation H).preservesBracket (standardPresentation J).preservesBracket

theorem rightAction_mul (x y : B) (m : A) :
    r.rightAction (x * y) m = r.rightAction y (r.rightAction x m) :=
  PairHecke.restrictionRightLinear_mul (D).summand (D).internal (D).finite
    (S).summand (S).internal (S).finite r.restriction
    (standardPresentation H).preservesBracket (standardPresentation J).preservesBracket x y m

theorem rightAction_commute (a : A) (b : B) (m : A) :
    a * r.rightAction b m = r.rightAction b (a * m) :=
  (PairHecke.restrictionRightLinear_left (D).summand (D).internal (D).finite
    (S).summand (S).internal (S).finite r.restriction
    (standardPresentation H).preservesBracket (standardPresentation J).preservesBracket b a m).symm

variable (X : GK.{0} J)

def sourceAction : B →ₗ[ℂ] Module.End ℂ X.V where
  toFun := X.heckeAction
  map_add' := map_add X.heckeAction
  map_smul' := map_smul X.heckeAction

local notation "L₀" => sourceAction X
local notation "R" => r.rightAction
local notation "mulA" => NonUnitalAlgHom.lmul ℂ A

abbrev bernsteinCarrier := BalancedTensor.Carrier R L₀

/-- Left multiplication on the first factor. -/
def bernsteinAction : A →ₙₐ[ℂ] Module.End ℂ (r.bernsteinCarrier X) :=
  BalancedTensor.leftAction R L₀ mulA r.rightAction_commute

theorem bernstein_localUnit (v : r.bernsteinCarrier X) :
    ∃ s, ∀ t, s ⊆ t → r.bernsteinAction X (GK.compactIdempotent H t) v = v :=
  BalancedTensor.exists_localUnit_leftAction R L₀ mulA r.rightAction_commute
    (GK.compactIdempotent H) (GK.idempotent_left H) v

/-- The group and Lie actions on the balanced tensor product. -/
abbrev bernsteinSpace : GK.{0} H :=
  GK.ofHeckeAction H (V := r.bernsteinCarrier X) (r.bernsteinAction X) (r.bernstein_localUnit X)

theorem bernstein_heckeAction : (r.bernsteinSpace X).heckeAction = r.bernsteinAction X :=
  GK.heckeAction_ofHeckeAction H (V := r.bernsteinCarrier X) _ (r.bernstein_localUnit X)

def bernsteinTmul : A →ₗ[ℂ] X.V →ₗ[ℂ] (r.bernsteinSpace X).V :=
  TensorProduct.curry (BalancedTensor.relations R L₀).mkQ

variable {X} {Y Z : GK.{0} J}

set_option maxHeartbeats 540000 in
def bernsteinMap (f : X ⟶ Y) : r.bernsteinSpace X ⟶ r.bernsteinSpace Y :=
  (GK.heckeHomEquiv (r.bernsteinSpace X) (r.bernsteinSpace Y) _ _
    (r.bernstein_heckeAction X) (r.bernstein_heckeAction Y)).symm
      ⟨BalancedTensor.mapRight R L₀ (sourceAction Y) (GK.linear f) (GK.hecke_intertwines f),
       fun a v ↦ LinearMap.congr_fun (BalancedTensor.mapRight_leftAction R L₀ (sourceAction Y)
         mulA r.rightAction_commute (GK.linear f) (GK.hecke_intertwines f) a) v⟩

/-- Bernstein induction acts on a morphism by applying it to the second factor. -/
def bernstein : GK.{0} J ⥤ GK.{0} H where
  obj := r.bernsteinSpace
  map := r.bernsteinMap
  map_id X := GK.hom_ext (BalancedTensor.hom_ext R (sourceAction X) fun _ _ ↦ rfl)
  map_comp {X Y Z} f k := GK.hom_ext (BalancedTensor.hom_ext R (sourceAction X) fun _ _ ↦ rfl)

theorem bernstein_map_tmul (f : X ⟶ Y) (a : A) (x : X.V) :
    GK.linear (r.bernstein.map f) (r.bernsteinTmul X a x) =
      r.bernsteinTmul Y a (GK.linear f x) := rfl

instance bernstein_additive : r.bernstein.Additive where
  map_add := by
    intro X Y f k
    apply GK.hom_ext
    apply BalancedTensor.hom_ext R (sourceAction X)
    exact fun a x ↦ map_add (r.bernsteinTmul Y a) (GK.linear f x) (GK.linear k x)

/-- Left derived Bernstein induction on the shared category. -/
def leftBernstein (n : ℕ) : GK.{0} J ⥤ GK.{0} H :=
  r.bernstein.leftDerived n

end Langlands.RealCoveringGroups.HarishChandraPair.CompactMap
