import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourTrivialEnvelopingIntertwiner
import ClassicalFPP.IsotypicProjection

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

private local instance source_additive
    {K E : Type*} [Group K] [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ K E) (S : Subrepresentation ρ) :
    AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule

variable {K E V W F : Type*} [Group K] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup F] [Module ℂ F]
  {ρ : Representation ℂ K V} {η : Representation ℂ K W}

/-- Realization in the compact picture of a quotient of a submodule.
The image of the inclusion is stable under the enveloping algebra,
and the map onto the prescribed constituent intertwines its action. -/
theorem quotient_in_compact_picture {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    {κ : Representation ℂ K E} (i : κ.IntertwiningMap ρ) (q : κ.IntertwiningMap η)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (a : g →ₗ⁅ℂ⁆ Module.End ℂ E) (b : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (c : g →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hb : ∀ Y x, i (a Y x) = b Y (i x))
    (hc : ∀ Y x, q (a Y x) = c Y (q x)) :
    ∃ (N : Subrepresentation ρ) (p : N.toRepresentation.IntertwiningMap η),
      Function.Surjective p ∧
      ∃ hN : ∀ D x, x ∈ N.toSubmodule → lift ℂ b D x ∈ N.toSubmodule,
      ∀ D (x : N.toSubmodule), p ⟨lift ℂ b D x.val, hN D x.val x.property⟩ =
        lift ℂ c D (p x) := by
  let N := i.range
  let e : E ≃ₗ[ℂ] N.toSubmodule := LinearEquiv.ofInjective i.toLinearMap hi
  have he (k : K) (x : E) : e (κ k x) = N.toRepresentation k (e x) :=
    Subtype.ext (i.isIntertwining _ _ k x)
  let p : N.toRepresentation.IntertwiningMap η :=
    ⟨q.toLinearMap.comp e.symm.toLinearMap,fun k ↦ by
      apply LinearMap.ext
      intro x
      obtain ⟨y,rfl⟩ := e.surjective x
      change q (e.symm (N.toRepresentation k (e y))) = η k (q (e.symm (e y)))
      rw [← he,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
      exact q.isIntertwining _ _ k y⟩
  have hN : ∀ D x, x ∈ N.toSubmodule → lift ℂ b D x ∈ N.toSubmodule := by
    rintro D _ ⟨x,rfl⟩
    exact ⟨_,intertwines_enveloping_lift a b i.toLinearMap hb D x⟩
  refine ⟨N,p,hq.comp e.symm.surjective,hN,?_⟩
  intro D x
  obtain ⟨y,rfl⟩ := e.surjective x
  have he' : e (lift ℂ a D y) =
      ⟨lift ℂ b D (e y).val,hN D _ (e y).property⟩ :=
    Subtype.ext (intertwines_enveloping_lift a b i.toLinearMap hb D y)
  rw [← he']
  change q (e.symm (e _)) = lift ℂ c D (q (e.symm (e y)))
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  exact intertwines_enveloping_lift a c q.toLinearMap hc D y

end ClassicalFPP.SectionThree
