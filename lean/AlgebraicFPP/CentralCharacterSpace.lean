import SharedGK.Modules.Basic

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

/-- A family of central compact elements acting trivially in the
adjoint representation. The index set need not itself be a group. -/
structure CentralFamily (P : HarishChandraPair K g) (ι : Type) where
  point : ι → K
  central (t : ι) (k : K) : point t * k = k * point t
  adjoint (t : ι) (x : g) : P.adjoint (point t) x = x

namespace CentralFamily
variable {P : HarishChandraPair K g} (c : CentralFamily P ι) (χ : ι → ℂ)

/-- The simultaneous eigenspace for the given family. -/
def space (X : GK.{0} P) : Submodule ℂ X.V where
  carrier := {v | ∀ t, X.compactAction (c.point t) v = χ t • v}
  zero_mem' t := by rw [map_zero,smul_zero]
  add_mem' {v w} hv hw t := by rw [map_add,hv t,hw t,smul_add]
  smul_mem' a v hv t := by rw [map_smul,hv t,smul_comm]

theorem compact_mem (X : GK.{0} P) (k : K) (v : X.V) (hv : v ∈ c.space χ X) :
    X.compactAction k v ∈ c.space χ X := by
  intro t
  rw [← Module.End.mul_apply,← map_mul,c.central,map_mul,Module.End.mul_apply,
    hv t,map_smul]

theorem lie_mem (X : GK.{0} P) (x : g) (v : X.V) (hv : v ∈ c.space χ X) :
    X.lieAction x v ∈ c.space χ X := by
  intro t
  rw [X.isGK.2.1,c.adjoint,hv t,map_smul]

/-- This eigenspace is a subrepresentation for the joint action. -/
def jointSpace (X : GK.{0} P) : Subrepresentation X.obj.ρ where
  toSubmodule := c.space χ X
  apply_mem_toSubmodule := by
    intro m v hv
    rw [← X.joint_eq]
    exact (stable (ρ := X.compactAction) (σ := X.lieAction) (c.space χ X)
      (fun k w hw ↦ c.compact_mem χ X k w hw)
      (fun x w hw ↦ c.lie_mem χ X x w hw)).apply_mem_toSubmodule m hv

abbrev part (X : GK.{0} P) : GK.{0} P :=
  GK.submodule (X := X) (c.jointSpace χ X)

abbrev inclusion (X : GK.{0} P) : c.part χ X ⟶ X :=
  GK.inclusion (X := X) (c.jointSpace χ X)

theorem inclusion_injective (X : GK.{0} P) : Function.Injective (GK.linear (c.inclusion χ X)) :=
  Subtype.val_injective

theorem eigen (X : GK.{0} P) (v : (c.part χ X).V) (t : ι) :
    X.compactAction (c.point t) (GK.linear (c.inclusion χ X) v) =
      χ t • GK.linear (c.inclusion χ X) v := v.property t

end CentralFamily
end ABPTV
end ClassicalFPP
