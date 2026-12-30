import SharedGK.Modules.Basic
import AlgebraicFPP.CentralCharacterSpace
import ClassicalFPP.SectionTenExact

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
variable {K g ι : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]

namespace CentralFamily
variable {P : HarishChandraPair K g} (c : CentralFamily P ι) (χ : ι → ℂ)

variable {X Y : GK.{0} P}

/-- Every morphism of pair modules preserves all these eigenspaces. -/
theorem map_mem (f : X ⟶ Y) (v : X.V) (hv : v ∈ c.space χ X) :
    GK.linear f v ∈ c.space χ Y := by
  intro t
  rw [← GK.group f,hv t,map_smul]

/-- The induced morphism on the simultaneous eigenspace. -/
def mapPart (f : X ⟶ Y) : c.part χ X ⟶ c.part χ Y := by
  let m : (c.part χ X).V →ₗ[ℂ] (c.part χ Y).V :=
    (GK.linear f).restrict (fun v hv ↦ c.map_mem χ f v hv)
  refine GK.ofLinear m ?_ ?_
  · intro k v
    apply c.inclusion_injective χ Y
    exact GK.group f k (GK.linear (c.inclusion χ X) v)
  · intro x v
    apply c.inclusion_injective χ Y
    exact GK.lie f x (GK.linear (c.inclusion χ X) v)

abbrev functor : GK.{0} P ⥤ GK.{0} P where
  obj X := c.part χ X
  map f := c.mapPart χ f
  map_id _ := GK.hom_ext rfl
  map_comp _ _ := GK.hom_ext rfl

instance : (c.functor χ).Additive where
  map_add := by intros; exact GK.hom_ext rfl

theorem natural (f : X ⟶ Y) (v : (c.part χ X).V) :
    GK.linear (c.inclusion χ Y) (GK.linear (c.mapPart χ f) v) =
    GK.linear f (GK.linear (c.inclusion χ X) v) := rfl

instance : (c.functor χ).PreservesMonomorphisms where
  preserves {X Y} f hf := by
    apply GK.mono_of_injective
    intro u v huv
    apply c.inclusion_injective χ X
    apply GK.injective f
    exact congrArg (GK.linear (c.inclusion χ Y)) huv

end CentralFamily
end ABPTV
end ClassicalFPP
