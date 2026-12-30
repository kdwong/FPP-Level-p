import ClassicalFPP.FirstLevel
import AlgebraicFPP.CompactSpan

/-! The subspace spanned by the images of two compact types. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct
variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} (X : GK.{0} P)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ K V)

theorem image_mem_isotypic (f : τ.IntertwiningMap X.compactAction) (v : V) :
    f v ∈ isotypic τ X.compactAction :=
  ⟨f ⊗ₜ[ℂ] v,rfl⟩

theorem isotypic_le_iff (S : Submodule ℂ X.V) :
    isotypic τ X.compactAction ≤ S ↔
      ∀ f : τ.IntertwiningMap X.compactAction, ∀ v : V, f v ∈ S := by
  refine ⟨fun h f v ↦ h (image_mem_isotypic X τ f v),?_⟩
  rintro h _ ⟨x,rfl⟩
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact S.zero_mem
  | tmul f v => exact h f v
  | add _ _ hx hy => rw [map_add]; exact S.add_mem hx hy

def compactIsotypic : Subrepresentation X.compactAction where
  toSubmodule := isotypic τ X.compactAction
  apply_mem_toSubmodule := by
    intro k v hv
    have h : isotypic τ X.compactAction ≤
        (isotypic τ X.compactAction).comap (X.compactAction k) := by
      rw [isotypic_le_iff]
      intro f w
      change X.compactAction k (f w) ∈ isotypic τ X.compactAction
      rw [← f.isIntertwining _ _]
      exact image_mem_isotypic _ _ _ _
    exact h hv

theorem compactIsotypic_fg [Module.Finite ℂ V]
    [Module.Finite ℂ (τ.IntertwiningMap X.compactAction)] :
    (compactIsotypic X τ).toSubmodule.FG := by
  change (LinearMap.range (multiplicityEvaluation τ X.compactAction)).FG
  rw [← Submodule.map_top]
  exact Module.Finite.fg_top.map _

variable {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ K W)
/-- Sum of all copies of the two compact representations. -/
def twoTypes : Subrepresentation X.compactAction :=
  compactIsotypic X τ ⊔ compactIsotypic X σ

theorem twoTypes_fg [Module.Finite ℂ V] [Module.Finite ℂ W]
    [Module.Finite ℂ (τ.IntertwiningMap X.compactAction)]
    [Module.Finite ℂ (σ.IntertwiningMap X.compactAction)] :
    (twoTypes X τ σ).toSubmodule.FG :=
  (compactIsotypic_fg X τ).sup (compactIsotypic_fg X σ)

theorem twoTypes_le (S : Submodule ℂ X.V)
    (ht : ∀ f : τ.IntertwiningMap X.compactAction, ∀ v, f v ∈ S)
    (hs : ∀ f : σ.IntertwiningMap X.compactAction, ∀ w, f w ∈ S) :
    (twoTypes X τ σ).toSubmodule ≤ S :=
  sup_le ((isotypic_le_iff X τ S).mpr ht) ((isotypic_le_iff X σ S).mpr hs)

theorem firstType_le :
    isotypic τ X.compactAction ≤ (twoTypes X τ σ).toSubmodule :=
  (le_sup_left : (isotypic τ X.compactAction) ≤ _ ⊔ isotypic σ X.compactAction)

theorem secondType_le :
    isotypic σ X.compactAction ≤ (twoTypes X τ σ).toSubmodule :=
  (le_sup_right : (isotypic σ X.compactAction) ≤ isotypic τ X.compactAction ⊔ _)

end ClassicalFPP.ABPTV
