import AlgebraicFPP.CompactTypeEquiv
import AlgebraicFPP.CompactSpanGeneration

/-! Generation by all copies of two prescribed compact representations. -/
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
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ K V)
variable {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ K W)
local notation "D" => twoTypes X τ σ
local notation "Y" => GK.submodule (X := X) (compactSpan X (D))
local notation "j₀" => GK.inclusion (X := X) (compactSpan X (D))
local notation "i₀" => GK.linear (j₀)

theorem generators_twoTypes_le (U : Submodule ℂ (Y).V)
    (ht : ∀ f : τ.IntertwiningMap (Y).compactAction, ∀ v, f v ∈ U)
    (hs : ∀ f : σ.IntertwiningMap (Y).compactAction, ∀ w, f w ∈ U) :
    generators X (D) ≤ U := by
  have h : (D).toSubmodule ≤ U.map (i₀) := by
    refine twoTypes_le X τ σ _ ?_ ?_
    · intro f v
      exact ⟨_,ht (compactHomEquiv X (D) τ (firstType_le X τ σ) f) v,rfl⟩
    · intro f w
      exact ⟨_,hs (compactHomEquiv X (D) σ (secondType_le X τ σ) f) w,rfl⟩
  intro v hv
  obtain ⟨w,hw,he⟩ := h (show (i₀) v ∈ (D).toSubmodule from hv)
  exact (show w = v from Subtype.ext he) ▸ hw

theorem twoTypes_generate (U : Submodule ℂ (Y).V)
    (ht : ∀ f : τ.IntertwiningMap (Y).compactAction, ∀ v, f v ∈ U)
    (hs : ∀ f : σ.IntertwiningMap (Y).compactAction, ∀ w, f w ∈ U)
    (hu : ∀ A v, v ∈ U → (Y).lieAction A v ∈ U) : U = ⊤ :=
  generated_by_compact X (D) U (generators_twoTypes_le X τ σ U ht hs) hu

end ClassicalFPP.ABPTV
