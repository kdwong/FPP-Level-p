import SharedGK.Modules.Basic
import AlgebraicFPP.CentralCharacterFunctor
import SharedGK.Subquotients.SubquotientCriterion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraSubquotients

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

open Representation
variable {X Y : GK.{0} P}

/-- Lifting along the compact-equivariant section suffices for
surjectivity on each simultaneous eigenspace. -/
theorem surjective_part (f : X ⟶ Y) [Epi f] :
    Function.Surjective (GK.linear (c.mapPart χ f)) := by
  let q : X.compactAction.IntertwiningMap Y.compactAction :=
    ⟨GK.linear f,fun k ↦ LinearMap.ext (GK.group f k)⟩
  obtain ⟨s,hs⟩ := exists_intertwining_lift_of_semisimple
    (X.isGK.1.semisimple P.reductive) q (GK.surjective f) (IntertwiningMap.id _)
  intro v
  let y := GK.linear (c.inclusion χ Y) v
  have hm : s.toLinearMap y ∈ c.space χ X := by
    intro t
    have he : Y.compactAction (c.point t) y = χ t • y := c.eigen χ Y v t
    have hi : s.toLinearMap (Y.compactAction (c.point t) y) =
        X.compactAction (c.point t) (s.toLinearMap y) :=
      LinearMap.congr_fun (s.isIntertwining' (c.point t)) y
    rw [← hi]
    rw [he,map_smul]
  refine ⟨⟨s.toLinearMap y,hm⟩,c.inclusion_injective χ Y ?_⟩
  exact hs y

instance : (c.functor χ).PreservesEpimorphisms where
  preserves f _ := GK.epi_of_surjective _ (c.surjective_part χ f)

/-- Factoring an intertwiner whose image lies in the specified eigenspace. -/
def lift (f : X ⟶ Y) (hf : ∀ v, GK.linear f v ∈ c.space χ Y) : X ⟶ c.part χ Y :=
  GK.ofLinear ((GK.linear f).codRestrict (c.space χ Y) hf)
    (fun k v ↦ c.inclusion_injective χ Y (GK.group f k v))
    (fun x v ↦ c.inclusion_injective χ Y (GK.lie f x v))

theorem part_eigen (X : GK.{0} P) (t : ι) (v : (c.part χ X).V) :
    (c.part χ X).compactAction (c.point t) v = χ t • v := by
  apply c.inclusion_injective χ X
  rw [GK.group,map_smul]
  exact c.eigen χ X v t

/-- Taking the character space leaves a module of this character unchanged. -/
def partIso (X : GK.{0} P) (h : ∀ v, v ∈ c.space χ X) : c.part χ X ≅ X where
  hom := c.inclusion χ X
  inv := c.lift χ (𝟙 X) h
  hom_inv_id := by
    apply GK.hom_ext
    apply LinearMap.ext
    intro v
    apply c.inclusion_injective χ X
    rfl
  inv_hom_id := GK.hom_ext rfl

end CentralFamily
end ABPTV
end ClassicalFPP
