import SharedGK.Modules.Basic
import AlgebraicFPP.Lemma310
import AlgebraicFPP.HCObject
import ClassicalFPP.UnitaryPairProjection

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

include K in
/-- Lemma 3.10 for an actual unitary Harish-Chandra coefficient.
The finite decomposition is deduced from admissibility, finite
generation, and the invariant positive form. -/
theorem lemma310_hc
    (hspan : (par).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi : ∀ X : par, X.val ∈ P.inclusion.range →
      X ∈ T.parabolicData.parabolicPair.inclusion.range)
    (δ : CompactType A₀) (χ₀ : PairCharacter T.parabolicData.parabolicPair)
    (ht : (χ₀.value : B) = 1)
    (Z : HC.{0} R₀.pair) {γ : PairConjugation L}
    (hu : (inCoordinates R₀ Z).IsUnitarizable γ)
    (hm : letI := δ.action
          letI := ((T.parameterFunctor χ₀ hP).obj (inCoordinates R₀ Z)).coaction
          Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ)
            ((T.parameterFunctor χ₀ hP).obj (inCoordinates R₀ Z)).V) = 1) :
    ∃ (d : ℕ) (V : Fin d → ClassicalFPP.Representations.{0} L) (b : Bicone V),
      Nonempty b.IsBilimit ∧ Nonempty (inCoordinates R₀ Z ≅ b.pt) ∧
      (∀ j, (V j).IsIrreducible) ∧
      ∃ i : Fin d, ∀ (χ : PairCharacter T.parabolicData.parabolicPair), (χ.value : B) = 1 →
        ∀ j, δ.Occurs ((T.parameterFunctor χ hP).obj (V j)).coaction ↔ j = i := by
  have hz := inCoordinates_hc R₀ Z
  have ha : (inCoordinates R₀ Z).CompactAdmissible :=
    (inCoordinates R₀ Z).finite_compactHom hz
  obtain ⟨d,V,b,⟨hb⟩,hs,⟨e⟩⟩ := finite_irreducible_sum_of_admissible R₀.separates
    hu ha ((inCoordinates R₀ Z).isHarishChandra_iff.mp hz).1
  refine ⟨d,V,b,⟨hb⟩,⟨e⟩,hs,lemma310 K T hP hspan hi δ b hb χ₀ ht ?_⟩
  exact (compactMultiplicity_finrank_eq_of_iso δ
    ((T.parameterFunctor χ₀ hP).mapIso e)).symm.trans hm

end ClassicalFPP.SectionThree
