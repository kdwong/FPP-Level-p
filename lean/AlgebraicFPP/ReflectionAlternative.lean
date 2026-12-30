import SharedGK.Modules.Basic
import SharedGK.Subquotients.SubquotientCriterion
import AlgebraicFPP.ReflectionDifferential
import AlgebraicFPP.ReflectionSimple
import AlgebraicFPP.ReflectionProjection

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
variable {K J : Type} [Group K] [Group J]

variable {g l : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]

namespace ReflectionPair
variable {H : HarishChandraPair K g} {Q : HarishChandraPair J l} (C : ReflectionPair H Q)
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- The extension and induction alternatives for a simple module of
the identity component. These are distinguished by the dimensions of
the fibres of the first projection. -/
theorem alternative [Nontrivial V] (h : IsGKModule H ρ σ)
    (hs : IsSimpleModule (jointActionAlgebra ρ σ) V) :
    ∃ (Z : GK.{0} Q) (f : Representation.IntertwiningMap
        (Z.compactAction.comp C.i) ρ),
      Simple Z ∧ (∀ x v, f (Z.lieAction x v) = σ (C.p x) (f v)) ∧
      (Function.Bijective f ∨
        Function.Bijective fun v ↦ (f v,f (Z.compactAction C.cosets.r v))) := by
  classical
  let Y : GK.{0} Q := ofActions (C.isGK ρ σ h)
  by_cases hfull : IsSimpleModule (jointActionAlgebra (C.compact ρ)
      (C.differential σ)) (V × V)
  · let f : Representation.IntertwiningMap (Y.compactAction.comp C.i) ρ :=
      ⟨LinearMap.fst ℂ V V,fun k ↦ LinearMap.ext (C.cosets.value_pos ρ k)⟩
    refine ⟨Y,f,(GK.simple_iff Y).mpr hfull,fun _ _ ↦ rfl,Or.inr ?_⟩
    have he : (fun v ↦ (f v,f (Y.compactAction C.cosets.r v))) =
        (id : V × V → V × V) := by
      funext v
      exact Prod.ext rfl (C.cosets.value_reflection ρ v)
    rw [he]
    exact Function.bijective_id
  have hw : ∃ W : Submodule ℂ (V × V),
      (∀ k v, v ∈ W → C.compact ρ k v ∈ W) ∧
      (∀ x v, v ∈ W → C.differential σ x v ∈ W) ∧ W ≠ ⊥ ∧ W ≠ ⊤ := by
    by_contra hnone
    apply hfull
    apply (isSimpleModule_jointActionModule_iff (C.compact ρ) (C.differential σ)).mpr
    intro W hk hl
    by_contra! e
    exact hnone ⟨W,hk,hl,e⟩
  obtain ⟨W,hk,hl,hb,ht⟩ := hw
  let U := stable (ρ := C.compact ρ) (σ := C.differential σ) W
    (fun k _ hv ↦ hk k _ hv) (fun x _ hv ↦ hl x _ hv)
  let Z : GK.{0} Q := GK.submodule (X := Y) U
  let f : Representation.IntertwiningMap (Z.compactAction.comp C.i) ρ :=
    ⟨(LinearMap.fst ℂ V V).comp W.subtype,
      fun k ↦ LinearMap.ext fun v ↦ C.cosets.value_pos ρ k (W.subtype v)⟩
  have hf : Function.Bijective f :=
    ⟨C.injective_fst ρ σ hs W hk hl ht,C.surjective_fst ρ σ hs W hk hl hb⟩
  have he (x : l) (v : Z.V) : f (Z.lieAction x v) = σ (C.p x) (f v) := rfl
  exact ⟨Z,f,(GK.simple_iff Z).mpr
    (C.simple_of_projection ρ σ Z.compactAction Z.lieAction hs f hf he),he,Or.inl hf⟩

end ReflectionPair
end ABPTV
end ClassicalFPP
