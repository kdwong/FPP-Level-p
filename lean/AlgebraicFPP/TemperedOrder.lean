import SharedGK.Modules.Basic
import AlgebraicFPP.TemperedInducingLine
import AlgebraicFPP.TemperedCarrier
import AlgebraicFPP.Lemma310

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

open ABPTV
open scoped Classical

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀


variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates B l} [R₀ : L.Presentation]
    (K : CompactRealization A₀) (T : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "par" => T.parabolicData.parabolic
open CategoryTheory.Limits

open ClassicalFPP.Representations

variable (χ₀ : PairCharacter T.parabolicData.parabolicPair)
    (δ : CompactType A₀)
local notation "I₀" => T.parameterFunctor χ₀ hP
local notation "e₀" => T.parameterEvaluation hP χ₀

include K in
/-- Lemma 3.10 without a prior decomposition. For a unitarizable
admissible inducing module there is a simple direct summand whose
induction contains δ at every twist. Any simple submodule with this
property at one twist factors through the selected inclusion. -/
theorem lemma310_of_unitary
    (hspan : (par).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi : ∀ X : par, X.val ∈ P.inclusion.range →
      X ∈ T.parabolicData.parabolicPair.inclusion.range)
    (Z : ClassicalFPP.Representations.{0} L)
    {γ : PairConjugation L} (hu : Z.IsUnitarizable γ)
    (ha : Z.CompactAdmissible) (ht : (χ₀.value : B) = 1)
    (hm : letI := δ.action
          letI := ((I₀).obj Z).coaction
          Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ)
            ((I₀).obj Z).V) = 1) :
    ∃ (U : ClassicalFPP.Representations.{0} L) (i : U ⟶ Z) (p : Z ⟶ U),
      U.IsIrreducible ∧ i ≫ p = 𝟙 U ∧
      ∀ (χ : PairCharacter T.parabolicData.parabolicPair), (χ.value : B) = 1 →
        δ.Occurs ((T.parameterFunctor χ hP).obj U).coaction ∧
        ∀ (V : ClassicalFPP.Representations.{0} L) (j : V ⟶ Z),
          V.IsIrreducible → δ.Occurs ((T.parameterFunctor χ hP).obj V).coaction →
          j ≫ p ≫ i = j := by
  have hz := locallyFiniteSum_of_unitary R₀.separates hu ha
  obtain ⟨U,i,p,hU,hpi,ho⟩ := select_tempered_summand K T hP χ₀ δ hspan Z hz
    (occurs_of_single_copy T hP χ₀ δ Z hm)
  refine ⟨U,i,p,hU,hpi,fun χ hχ ↦
    ⟨(occurs_independent_of_twist K T hP hspan hi δ U χ₀ χ ht hχ).mp ho,?_⟩⟩
  intro V j hV hv
  exact tempered_projection_unique K T hP χ₀ δ hspan Z hm i p hpi j hV ho
    ((occurs_independent_of_twist K T hP hspan hi δ V χ χ₀ hχ ht).mp hv)

end ClassicalFPP.SectionThree
