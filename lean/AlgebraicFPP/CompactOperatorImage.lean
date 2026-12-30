import SharedGK.Modules.Basic
import ClassicalFPP.AlgebraicKnappStein

noncomputable section
open Representation
set_option autoImplicit false
namespace ClassicalFPP

variable {K U V W X : Type*} [Group K]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    {ρ : Representation ℂ K U} {σ : Representation ℂ K V}
    {π : Representation ℂ K W} {ω : Representation ℂ K X}

/-- The image representation does not depend on the two identifications
of the compact spaces used to write the operator. -/
def compactOperatorImage (p : ρ.Equiv σ) (f : σ.IntertwiningMap π) (b : π.Equiv ω) :
    (b.toIntertwiningMap.comp (f.comp p.toIntertwiningMap)).range.toRepresentation.Equiv
      f.range.toRepresentation := by
  let g := b.toIntertwiningMap.comp (f.comp p.toIntertwiningMap)
  have hr : f.range.toSubmodule.map b.toLinearMap = g.range.toSubmodule := by
    ext y
    constructor
    · rintro ⟨_, ⟨v,rfl⟩, rfl⟩
      refine ⟨p.symm v, ?_⟩
      exact congrArg (fun w ↦ b (f w)) (p.apply_symm_apply v)
    rintro ⟨u,rfl⟩
    exact ⟨f (p u), ⟨p u,rfl⟩,rfl⟩
  let E := (Submodule.equivMapOfInjective b.toLinearMap b.toLinearEquiv.injective
    f.range.toSubmodule).trans (LinearEquiv.ofEq _ _ hr)
  refine (Representation.Equiv.mk (ρ := f.range.toRepresentation)
    (σ := g.range.toRepresentation) E (fun k ↦ LinearMap.ext fun v ↦ ?_)).symm
  apply Subtype.ext
  exact LinearMap.congr_fun (b.isIntertwining' k) v.val

end ClassicalFPP
