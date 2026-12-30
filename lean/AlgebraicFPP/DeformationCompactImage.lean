import SharedGK.Modules.Basic
import AlgebraicFPP.DeformationQuotient
import ClassicalFPP.AlgebraicKnappStein
import AlgebraicFPP.HCObject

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
set_option maxHeartbeats 315000
set_option maxRecDepth 2900

private local instance source_additive
    {K E : Type*} [Group K] [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ K E) (S : Subrepresentation ρ) :
    AddCommGroup S.toSubmodule := Submodule.addCommGroup (R := ℂ) S.toSubmodule


universe u

variable {A g K : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] [Group K]
    {P : GKCoordinates A g} [R : P.Presentation]
    (ε : K →* WithConv (A →ₐ[ℂ] ℂ))

local notation:max "repOf" c:max => ((pointRepresentation c).comp ε)

/-- The chosen constituent of a family in a fixed compact picture is a
quotient of an invariant subspace of that picture. No epimorphism from
the complete induced module is needed. -/
theorem compact_subquotient (S₀ S J : ClassicalFPP.Representations.{u} P)
    (F : S₀.V ≃ₗ[ℂ] S.V)
    (hF : S.coact.comp F.toLinearMap = (F.toLinearMap.rTensor A).comp S₀.coact)
    (h : GK.IsSubquotient J S) :
    let α := F.symm.lieConj.toLieHom.comp S.action
    ∃ (N : Subrepresentation (repOf S₀.coaction))
      (q : IntertwiningMap N.toRepresentation (repOf J.coaction)),
      Function.Surjective q ∧
      ∃ hN : ∀ D x, x ∈ N.toSubmodule → lift ℂ α D x ∈ N.toSubmodule,
      ∀ D (x : N.toSubmodule), q ⟨lift ℂ α D x.val,hN D x.val x.property⟩ =
        lift ℂ J.lieAction D (q x) := by
  obtain ⟨T,i,q,hi,hq⟩ := h
  let Z : ClassicalFPP.Representations.{u} P := T
  let j : Z ⟶ S := i
  letI : CategoryTheory.Mono i := hi
  letI : Epi q := hq
  let π : Z ⟶ J := q
  let f : IntertwiningMap (repOf S.coaction) (repOf S₀.coaction) :=
    ⟨F.symm.toLinearMap,fun k ↦ LinearMap.ext fun x ↦ by
      apply F.injective
      change F (F.symm (atPoint (ε k).ofConv S.coaction x)) =
        F (atPoint (ε k).ofConv S₀.coaction (F.symm x))
      rw [F.apply_symm_apply]
      have he := atPoint_natural (ε k).ofConv F.toLinearMap hF.symm (F.symm x)
      exact (congrArg (atPoint (ε k).ofConv S.coaction) (F.apply_symm_apply x)).symm.trans he⟩
  refine quotient_in_compact_picture (f.comp (Representations.restrictMorphism ε j))
    (Representations.restrictMorphism ε π) (F.symm.injective.comp (GK.injective i))
    (GK.surjective q) Z.action (F.symm.lieConj.toLieHom.comp S.action) J.lieAction
    ?_ ((Representations.morphism_intertwines π).1)
  intro Y x
  change F.symm (Representations.linearMap j (Z.action Y x)) =
    F.symm (S.action Y (F (F.symm (Representations.linearMap j x))))
  rw [F.apply_symm_apply]
  exact congrArg F.symm ((Representations.morphism_intertwines j).1 Y x)

end ClassicalFPP.SectionThree
