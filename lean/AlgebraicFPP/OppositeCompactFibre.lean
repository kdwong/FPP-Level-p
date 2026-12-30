import SharedGK.Modules.Basic
import AlgebraicFPP.CompactRealization
import AlgebraicFPP.OrdinaryImageReciprocity
import ClassicalFPP.OrdinaryInductionAffineAction
import ClassicalFPP.PairHermitianDual
import ClassicalFPP.SectionFourTrivialFixedFibreWallEvaluation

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

variable {A₀ g₀ W U : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀


variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates B l} [R₀ : L.Presentation]
    (K : CompactRealization A₀) (T : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter T.parabolicData.parabolicPair) (Z : ClassicalFPP.Representations.{0} L)
local notation "S" => ((T.parameterFunctor χ hP).obj Z)
local notation "ev" => (T.parameterEvaluation hP χ Z)
local notation "par" => T.parabolicData.parabolic

variable (T' : OrdinaryInduction.NormalizedData P L)
    (χ' : PairCharacter T'.parabolicData.parabolicPair)
local notation "S'" => ((T'.parameterFunctor χ' hP).obj Z)
local notation "ev'" => (T'.parameterEvaluation hP χ' Z)
local notation "par'" => T'.parabolicData.parabolic

open SectionFour

/-- Normalized inductions from two parabolics with the same compact
intersection have a common compact realization. Both the parameter and
the nilradical may differ. The identification preserves evaluation. -/
theorem common_compact_fibre
    (hspan : (par).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi : ∀ X : par, X.val ∈ P.inclusion.range →
      X ∈ T.parabolicData.parabolicPair.inclusion.range)
    (hspan' : (par').toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi' : ∀ X : par', X.val ∈ P.inclusion.range →
      X ∈ T'.parabolicData.parabolicPair.inclusion.range)
    (hc : T.parabolicData.compact.coordinate = T'.parabolicData.compact.coordinate)
    (ht : (χ.value : B) = 1) (ht' : (χ'.value : B) = 1) :
    let π := (pointRepresentation (S).coaction).comp K.complexPoints
    let π' := (pointRepresentation (S').coaction).comp K.complexPoints
    ∃ e : Representation.Equiv π π', ∀ v, ev' (e v) = ev v := by
  intro π π'
  letI := (S).coaction
  letI := (S').coaction
  obtain ⟨f,hf⟩ := exists_normalizedEvaluation_lift_fixedFibre T' hP χ' Z (S).coaction ht'
    (T'.compactEvaluation_bijective hP χ' Z hspan' hi' _) R₀.separates (ev)
    (fun q v ↦ by
      rw [← hc]
      exact normalizedEvaluation_atPoint_fixedFibre T hP χ Z ht q v)
  obtain ⟨g',hg⟩ := exists_normalizedEvaluation_lift_fixedFibre T hP χ Z (S').coaction ht
    (T.compactEvaluation_bijective hP χ Z hspan hi _) R₀.separates (ev')
    (fun q v ↦ by
      rw [hc]
      exact normalizedEvaluation_atPoint_fixedFibre T' hP χ' Z ht' q v)
  have hf' (k v) : f (π k v) = π' k (f v) :=
    (atPoint_natural (K.complexPoints k).ofConv _ f.map_coact v).symm
  have hg' (k v) : g' (π' k v) = π k (g' v) :=
    (atPoint_natural (K.complexPoints k).ofConv _ g'.map_coact v).symm
  have hgf : Function.LeftInverse g' f := by
    intro v
    apply sub_eq_zero.mp
    apply T.parameterEvaluation_separating_compact_translates hP Z hspan
      K.complexPoints K.separating χ
    intro k
    change ev (π k (g' (f v) - v)) = 0
    rw [map_sub, ← hg', ← hf', map_sub, hg, hf, sub_self]
  have hfg : Function.RightInverse g' f := by
    intro v
    apply sub_eq_zero.mp
    apply T'.parameterEvaluation_separating_compact_translates hP Z hspan'
      K.complexPoints K.separating χ'
    intro k
    change ev' (π' k (f (g' v) - v)) = 0
    rw [map_sub, ← hf', ← hg', map_sub, hf, hg, sub_self]
  exact ⟨Representation.Equiv.mk
    (LinearEquiv.ofBijective f.toLinearMap ⟨hgf.injective,hfg.surjective⟩)
    (fun k ↦ LinearMap.ext (hf' k)),hf⟩

end ClassicalFPP.SectionThree
