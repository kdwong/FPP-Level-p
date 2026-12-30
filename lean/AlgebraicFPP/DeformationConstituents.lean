import SharedGK.Modules.Basic
import AlgebraicFPP.DeformationCompactImage
import AlgebraicFPP.DeformationLowestCopy
import ClassicalFPP.RationalSemisimple
import ClassicalFPP.ProductRationalOccurrences
import ClassicalFPP.ProductRationalIsotypic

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


local notation "Ray" => Set.Ici (0 : ℝ)
local notation "z" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)

universe u

variable {A₀ g₀ K : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀] [Group K]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀

local notation "p" q:arg c:max => ((pointRepresentation c).comp q)


open ABPTV
variable {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
  (ε : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))

/-- The selected lowest copy survives at each parameter, including
parameters at which the standard module is reducible. -/
theorem selected_compact_copy
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv) (hred : IsLinearlyReductive.{u} A)
    (S₀ S : ClassicalFPP.Representations.{u} P)
    (J : HC.{u} R.pair) (F : S₀.V ≃ₗ[ℂ] S.V)
    (hF : S.coact.comp F.toLinearMap = (F.toLinearMap.rTensor A).comp S₀.coact)
    (h : GK.IsSubquotient J.obj S) (μ : CompactType A₀)
    (hm : Module.finrank ℂ (IntertwiningMap (p ε μ.action) (p ε S₀.coaction)) = 1)
    (hμ : μ.Occurs (inCoordinates (P := P) R J).coaction) :
    let α := F.symm.lieConj.toLieHom.comp S.action
    ∃ (N : Subrepresentation (p ε S₀.coaction))
      (q : N.toRepresentation.IntertwiningMap (p ε (Representations.coaction (P := P) (R := R) J.obj))),
      Function.Surjective q ∧
      (∃ hN : ∀ D x, x ∈ N.toSubmodule → lift ℂ α D x ∈ N.toSubmodule,
        ∀ D (x : N.toSubmodule), q ⟨lift ℂ α D x.val,hN D x.val x.property⟩ =
          lift ℂ J.obj.lieAction D (q x)) ∧
      ∃ hj : isotypic (p ε μ.action) (p ε S₀.coaction) ≤ N.toSubmodule,
        ∀ v : isotypic (p ε μ.action) (p ε S₀.coaction), v ≠ 0 →
          q ⟨v.val,hj v.property⟩ ∈ μ.isotypic (inCoordinates (P := P) R J).coaction ∧
          q ⟨v.val,hj v.property⟩ ≠ 0 := by
  letI := restriction_semisimple ε hε hred S₀.coaction
  letI := restriction_irreducible ε hε μ.action μ.simple
  obtain ⟨N,q,hq,hN⟩ := compact_subquotient ε S₀ S (inCoordinates (P := P) R J) F hF h
  refine ⟨N,q,hq,hN,?_⟩
  rw [compactType_isotypic_eq_point_isotypic ε hε μ (inCoordinates (P := P) R J).coaction]
  exact lowest_copy_in_quotient (p ε μ.action) N q hq hm
    ((compactType_occurs_iff_point_occurs ε hε μ (inCoordinates (P := P) R J).coaction).mp hμ)

end ClassicalFPP.SectionThree
