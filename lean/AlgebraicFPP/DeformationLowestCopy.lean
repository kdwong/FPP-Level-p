import SharedGK.Modules.Basic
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

/-- In a subquotient containing a type of multiplicity one the unique
copy lies in the submodule and every nonzero vector of that copy
maps to a nonzero vector of the prescribed isotypic space. -/
theorem lowest_copy_in_quotient (μ : Representation ℂ K F)
    [IsIrreducible μ] [IsSemisimpleRepresentation ρ]
    (S : Subrepresentation ρ) (q : S.toRepresentation.IntertwiningMap η)
    (hq : Function.Surjective q) (hm : Module.finrank ℂ (μ.IntertwiningMap ρ) = 1)
    (ho : Occurs μ η) :
    ∃ h : isotypic μ ρ ≤ S.toSubmodule,
      ∀ v : isotypic μ ρ, v ≠ 0 →
        q ⟨v.val,h v.property⟩ ∈ isotypic μ η ∧ q ⟨v.val,h v.property⟩ ≠ 0 := by
  obtain ⟨f,hf⟩ := ho
  obtain ⟨h,_,hi⟩ :=
    isotypic_in_subquotient_of_multiplicity_one μ ρ η S q hq hm f hf
  refine ⟨h,fun v hv ↦ ⟨?_,?_⟩⟩
  · letI : Nontrivial (μ.IntertwiningMap ρ) :=
      Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hm]; exact Nat.one_pos)
    obtain ⟨j,hj⟩ := exists_ne (0 : μ.IntertwiningMap ρ)
    have he := isotypic_eq_range_of_multiplicity_one μ ρ j hj hm
    let g : μ.IntertwiningMap S.toRepresentation :=
      ⟨j.toLinearMap.codRestrict S.toSubmodule (fun x ↦ h (he.ge ⟨x,rfl⟩)),
        fun k ↦ LinearMap.ext fun x ↦ Subtype.ext (j.isIntertwining _ _ k x)⟩
    obtain ⟨x,hx⟩ := he.le v.property
    have h' : g x = ⟨v.val,h v.property⟩ := Subtype.ext hx
    rw [← h']
    exact ⟨q.comp g ⊗ₜ[ℂ] x,rfl⟩
  · intro hz
    apply hv
    apply hi
    change q _ = q (0 : S.toSubmodule)
    exact hz.trans (map_zero q).symm

end ClassicalFPP.SectionThree
