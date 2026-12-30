import AlgebraicFPP.TwoCompactTypes

/-! Preservation of compact multiplicities under passage to a generated submodule. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} (X : GK.{0} P)
variable (W : Subrepresentation X.compactAction)
local notation "S" => compactSpan X W
local notation "Y" => GK.submodule (X := X) (S)
local notation "j₀" => GK.inclusion (X := X) (S)
local notation "i₀" => GK.linear (j₀)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ K V)

/-- If the generating compact subspace contains the full isotypic subspace
of type `τ`, every copy of `τ` has a unique lift to the submodule. -/
def compactHomEquiv (h : isotypic τ X.compactAction ≤ W.toSubmodule) :
    (τ.IntertwiningMap X.compactAction) ≃ₗ[ℂ] (τ.IntertwiningMap (Y).compactAction) where
  toFun f :=
    ⟨f.toLinearMap.codRestrict (S).toSubmodule
      (fun v ↦ le_lieHull X W (h (image_mem_isotypic X τ f v))),
      fun k ↦ LinearMap.ext fun v ↦ Subtype.ext (f.isIntertwining _ _ k v)⟩
  invFun f :=
    (⟨i₀,fun k ↦ LinearMap.ext (GK.group (j₀) k)⟩ :
      (Y).compactAction.IntertwiningMap X.compactAction).comp f
  left_inv _ := IntertwiningMap.ext (LinearMap.ext fun _ ↦ rfl)
  right_inv _ := IntertwiningMap.ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)
  map_add' _ _ := IntertwiningMap.ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)
  map_smul' _ _ := IntertwiningMap.ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)

theorem compactHomEquiv_apply (h : isotypic τ X.compactAction ≤ W.toSubmodule)
    (f : τ.IntertwiningMap X.compactAction) (v : V) :
    (i₀) (compactHomEquiv X W τ h f v) = f v := rfl

theorem compactHomEquiv_symm_apply (h : isotypic τ X.compactAction ≤ W.toSubmodule)
    (f : τ.IntertwiningMap (Y).compactAction) (v : V) :
    (compactHomEquiv X W τ h).symm f v = (i₀) (f v) := rfl

end ClassicalFPP.ABPTV
