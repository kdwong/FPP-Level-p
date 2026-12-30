import AlgebraicFPP.CompactSpan

/-! Generation inside the compactly generated submodule. -/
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

/-- The given compact subspace, now viewed in the module it generates. -/
def generators : Submodule ℂ (Y).V := W.toSubmodule.comap (i₀)

theorem generators_finite (hw : W.toSubmodule.FG) : (generators X W).FG := by
  have : Module.Finite ℂ W.toSubmodule := Module.Finite.iff_fg.mpr hw
  let f : (generators X W) →ₗ[ℂ] W.toSubmodule :=
    ((i₀).comp (generators X W).subtype).codRestrict W.toSubmodule fun x ↦ x.property
  have hi : Function.Injective f := by
    intro x y h
    have he := congrArg (fun u : W.toSubmodule ↦ u.val) h
    apply Subtype.ext
    apply Subtype.ext
    exact he
  exact Module.Finite.iff_fg.mp (Module.Finite.of_injective f hi)

theorem generated_by_compact (U : Submodule ℂ (Y).V)
    (hw : generators X W ≤ U) (hu : ∀ Z v, v ∈ U → (Y).lieAction Z v ∈ U) : U = ⊤ := by
  have h : lieHull X W ≤ U.map (i₀) := by
    apply lieHull_le
    · intro x hx
      exact ⟨⟨x,le_lieHull X W hx⟩,hw hx,rfl⟩
    rintro Z _ ⟨v,hv,rfl⟩
    exact ⟨(Y).lieAction Z v,hu Z v hv,GK.lie (j₀) Z v⟩
  apply top_unique
  intro v _
  obtain ⟨w,hw,he⟩ := h (show i₀ v ∈ lieHull X W from v.property)
  exact (show w = v from Subtype.ext he) ▸ hw

theorem image_of_generators {Z : GK.{0} P} (f : (Y) ⟶ Z)
    (T : Subrepresentation Z.obj.ρ)
    (hf : ∀ v ∈ generators X W, GK.linear f v ∈ T) (v : (Y).V) :
    GK.linear f v ∈ T := by
  let U := T.toSubmodule.comap (GK.linear f)
  have ht : U = ⊤ := by
    apply generated_by_compact X W U (fun v hv ↦ hf v hv)
    intro A x hx
    change GK.linear f ((Y).lieAction A x) ∈ T.toSubmodule
    rw [GK.lie]
    exact T.apply_mem_toSubmodule (FreeMonoid.of (.inr A)) hx
  change v ∈ U
  rw [ht]
  trivial

end ClassicalFPP.ABPTV
