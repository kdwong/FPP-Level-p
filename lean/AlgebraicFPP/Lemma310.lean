import SharedGK.Modules.Basic
import AlgebraicFPP.OppositeCompactFibre
import AlgebraicFPP.TemperedSummand
import ClassicalFPP.ProductRationalOccurrences
import ClassicalFPP.TensorRepresentationInterchange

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
    {L : GKCoordinates B l} [L.Presentation]
    (K : CompactRealization A₀) (T : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "par" => T.parabolicData.parabolic
open CategoryTheory.Limits

include K in
theorem occurs_independent_of_twist
    (hspan : (par).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi : ∀ X : par, X.val ∈ P.inclusion.range →
      X ∈ T.parabolicData.parabolicPair.inclusion.range)
    (δ : CompactType A₀) (Z : ClassicalFPP.Representations.{0} L)
    (χ χ' : PairCharacter T.parabolicData.parabolicPair)
    (ht : (χ.value : B) = 1) (ht' : (χ'.value : B) = 1) :
    δ.Occurs ((T.parameterFunctor χ hP).obj Z).coaction ↔
      δ.Occurs ((T.parameterFunctor χ' hP).obj Z).coaction := by
  obtain ⟨e,_⟩ := common_compact_fibre K T hP χ Z T χ' hspan hi hspan hi rfl ht ht'
  rw [compactType_occurs_iff_point_occurs K.complexPoints K.separating,
    compactType_occurs_iff_point_occurs K.complexPoints K.separating]
  exact ⟨occurs_target_equiv e, occurs_target_equiv e.symm⟩

include K in
/-- Lemma 3.10. Choose an orthogonal direct sum in the tempered
coefficient. If the multiplicity in one induced module equals one,
the same index is selected at every real twist of the other factors. -/
theorem lemma310
    (hspan : (par).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi : ∀ X : par, X.val ∈ P.inclusion.range →
      X ∈ T.parabolicData.parabolicPair.inclusion.range)
    (δ : CompactType A₀)
    {I : Type*} [Fintype I] {Z : I → ClassicalFPP.Representations.{0} L}
    (b : Bicone Z) (hb : b.IsBilimit)
    (χ₀ : PairCharacter T.parabolicData.parabolicPair)
    (ht : (χ₀.value : B) = 1)
    (hm : letI := δ.action
          letI := ((T.parameterFunctor χ₀ hP).obj b.pt).coaction
          Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ)
            ((T.parameterFunctor χ₀ hP).obj b.pt).V) = 1) :
    ∃ i : I, ∀ (χ : PairCharacter T.parabolicData.parabolicPair), (χ.value : B) = 1 →
      ∀ j, δ.Occurs ((T.parameterFunctor χ hP).obj (Z j)).coaction ↔ j = i := by
  obtain ⟨i,ho,hu⟩ := Representations.unique_compact_summand
    ((T.parameterFunctor χ₀ hP).mapBicone b)
    (T.parameterFunctor_tempered_bilimit χ₀ hP b hb) δ hm
  refine ⟨i,fun χ hχ j ↦ ?_⟩
  rw [occurs_independent_of_twist K T hP hspan hi δ (Z j) χ χ₀ hχ ht]
  exact ⟨hu j, fun h ↦ by subst j; exact ho⟩

end ClassicalFPP.SectionThree
