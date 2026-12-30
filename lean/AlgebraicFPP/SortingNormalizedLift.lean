import SharedGK.Modules.Basic
import AlgebraicFPP.SortingCompactExtension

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

open scoped MonoidAlgebra


open Module

variable {K U V J : Type*} [Group K]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup J] [Module ℂ J]
  {μ : Representation ℂ K U} {ρ : Representation ℂ K V} {κ : Representation ℂ K J}
  [IsSemisimpleRepresentation ρ]

/-- For a type of multiplicity one, a prescribed compact intertwiner
into the quotient fixes the normalization. No extension of the quotient
map as a homomorphism of Lie modules is asserted. -/
theorem sorting_normalized_lift
    (N : Subrepresentation ρ) (q : N.toRepresentation.IntertwiningMap κ)
    (hq : Function.Surjective q)
    (j : μ.IntertwiningMap ρ) (hj : j ≠ 0)
    (hm : Module.finrank ℂ (μ.IntertwiningMap ρ) = 1)
    (i : μ.IntertwiningMap κ)
    {D : Type*} (π : D → Module.End ℂ V) (σ : D → Module.End ℂ J)
    (hN : ∀ d x, x ∈ N.toSubmodule → π d x ∈ N.toSubmodule)
    (hπ : ∀ d (x : N.toSubmodule), q ⟨π d x.val,hN d x.val x.property⟩ = σ d (q x)) :
    ∃ Q : ρ.IntertwiningMap κ, (∀ u, Q (j u) = i u) ∧
      ∀ d u, Q (π d (j u)) = σ d (Q (j u)) := by
  let incl : N.toRepresentation.IntertwiningMap ρ := ⟨N.toSubmodule.subtype,fun _ ↦ rfl⟩
  letI : IsSemisimpleModule ℂ[K] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp inferInstance
  letI : IsSemisimpleModule ℂ[K] N.toRepresentation.asModule :=
    IsSemisimpleModule.of_injective (IntertwiningMap.equivLinearMapAsModule _ _ incl)
      (fun _ _ h ↦ Subtype.ext h)
  obtain ⟨u₀,hu₀⟩ := IsSemisimpleModule.lifting_property
    (IntertwiningMap.equivLinearMapAsModule _ _ q) hq
    (IntertwiningMap.equivLinearMapAsModule _ _ i)
  let f := (IntertwiningMap.equivLinearMapAsModule μ N.toRepresentation).symm u₀
  have hf (u : U) : q (f u) = i u := LinearMap.congr_fun hu₀ u
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' j hj).mp hm (incl.comp f)
  have he (u : U) : c • j u = (f u).val := DFunLike.congr_fun hc u
  obtain ⟨Q,hQ⟩ := sorting_compact_extension N q
  have hy (x : V) : (c • Q) x = Q (c • x) := (map_smul Q c x).symm
  have hjQ (u : U) : (c • Q) (j u) = i u := by
    rw [hy,he,hQ,hf]
  refine ⟨c • Q,hjQ,?_⟩
  intro d u
  rw [hjQ,hy,← map_smul,he]
  exact (hQ ⟨_,hN d _ (f u).property⟩).trans ((hπ d (f u)).trans (congrArg (σ d) (hf u)))

end ClassicalFPP.SectionThree
