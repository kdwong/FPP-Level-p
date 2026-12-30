import SharedGK.Modules.Basic
import AlgebraicFPP.TemperedParabolics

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
/-- Lemma 3.10 with two parabolics and two realizations of the tempered
induction. The first realization alone is required to be unitarizable,
admissible, and to have multiplicity one after induction. -/
theorem lemma310_change_parabolic
    (hspan : (par).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi : ∀ X : par, X.val ∈ P.inclusion.range →
      X ∈ T.parabolicData.parabolicPair.inclusion.range)
    (Z : ClassicalFPP.Representations.{0} L)
    {γ : PairConjugation L} (hu : Z.IsUnitarizable γ)
    (ha : Z.CompactAdmissible) (ht : (χ₀.value : B) = 1)
    (hm : letI := δ.action
          letI := ((I₀).obj Z).coaction
          Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ)
            ((I₀).obj Z).V) = 1)
    (T' : OrdinaryInduction.NormalizedData P L)
    (hspan' : T'.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi' : ∀ X : T'.parabolicData.parabolic, X.val ∈ P.inclusion.range →
      X ∈ T'.parabolicData.parabolicPair.inclusion.range)
    (hc : T.parabolicData.compact.coordinate = T'.parabolicData.compact.coordinate)
    {Z' : ClassicalFPP.Representations.{0} L} (e : Z ≅ Z') :
    ∃ (U : ClassicalFPP.Representations.{0} L) (i : U ⟶ Z) (p : Z ⟶ U),
      U.IsIrreducible ∧ i ≫ p = 𝟙 U ∧
      δ.Occurs ((I₀).obj U).coaction ∧
      ∀ (χ' : PairCharacter T'.parabolicData.parabolicPair), (χ'.value : B) = 1 →
        δ.Occurs ((T'.parameterFunctor χ' hP).obj U).coaction ∧
        ∀ (V : ClassicalFPP.Representations.{0} L) (j : V ⟶ Z'),
          V.IsIrreducible → δ.Occurs ((T'.parameterFunctor χ' hP).obj V).coaction →
          ∃! u : V ⟶ U, u ≫ i ≫ e.hom = j := by
  obtain ⟨U,i,p,hU,hpi,h⟩ := lemma310_of_unitary K T hP χ₀ δ hspan hi Z hu ha ht hm
  obtain ⟨hU₀,hV₀⟩ := h χ₀ ht
  refine ⟨U,i,p,hU,hpi,hU₀,fun χ' ht' ↦ ?_⟩
  have hocc (V : ClassicalFPP.Representations.{0} L) :
      δ.Occurs ((I₀).obj V).coaction ↔
        δ.Occurs ((T'.parameterFunctor χ' hP).obj V).coaction := by
    obtain ⟨b,_⟩ := common_compact_fibre K T hP χ₀ V T' χ' hspan hi hspan' hi' hc ht ht'
    exact compact_occurs_of_fibre_equiv K _ _ δ b
  refine ⟨(hocc U).mp hU₀,?_⟩
  intro V j hV hv
  have hji := hV₀ V (j ≫ e.inv) hV ((hocc V).mpr hv)
  refine ⟨(j ≫ e.inv) ≫ p, ?_, ?_⟩
  · simpa only [Category.assoc, e.inv_hom_id, Category.comp_id] using
      congrArg (fun t ↦ t ≫ e.hom) hji
  · intro u he
    rw [← he]
    simp only [Category.assoc, e.hom_inv_id_assoc, Category.comp_id, hpi]

end ClassicalFPP.SectionThree
