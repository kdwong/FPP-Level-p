import SharedGK.Modules.Basic
import AlgebraicFPP.OrdinaryImageReciprocity
import ClassicalFPP.OrdinaryCompactFixedFibre
import ClassicalFPP.SectionFiveQuaternionicEvaluationDetermines

/-! Compact comparison for arbitrary parabolics with the same compact
Levi. The induction characters may vary, including across a wall. -/
noncomputable section
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
  (N D : NormalizedData P L) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (χ : PairCharacter N.parabolicData.parabolicPair)
  (ψ : PairCharacter D.parabolicData.parabolicPair) (Z : Representations.{0} L)

abbrev MeetsCompact : Prop :=
  N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤ ∧
  ∀ x : N.parabolicData.parabolic, x.val ∈ P.inclusion.range →
    x ∈ N.parabolicData.parabolicPair.inclusion.range

local notation "X" => (N.parameterFunctor χ hP).obj Z
local notation "Y" => (D.parameterFunctor ψ hP).obj Z

/-- Existence of the compact map for two different parabolics. -/
theorem lift_other_order (hc : N.parabolicData.compact.coordinate = D.parabolicData.compact.coordinate)
    (hD : D.MeetsCompact) (hχ : (χ.value : B) = 1) (hψ : (ψ.value : B) = 1) :
    letI := (X).coaction
    letI := (Y).coaction
    ∃ f : Hom ℂ A (X).V (Y).V, ∀ v, D.parameterEvaluation hP ψ Z (f v) =
      N.parameterEvaluation hP χ Z v := by
  let _ := (X).coaction
  let _ := (Y).coaction
  let _ := Z.coaction
  let c := (X).coaction
  let F := N.parameterEvaluationFixedFibre hP χ Z c hχ
  let G := D.parameterEvaluationFixedFibre hP ψ Z c hψ
  let u : TauCeti.Comodule ℂ B (X).V :=
    corestrictRationalComodule N.parabolicData.compact.coordinate.toCoalgHom c
  let v : TauCeti.Comodule ℂ B (X).V :=
    corestrictRationalComodule D.parabolicData.compact.coordinate.toCoalgHom c
  have e : u = v := by unfold u v; rw [hc]
  let _ := v
  have hs := (D.parameterEvaluationFixedFibre_bijective hP ψ Z c hψ
    (D.compactEvaluation_bijective hP ψ Z hD.1 hD.2 c)).2
  let id := Hom.id ℂ A (X).V
  obtain ⟨f,hf⟩ := hs (homAlongCoaction (U := (X).V) (V := Z.V) (b := Z.coaction) e rfl (F id))
  refine ⟨f,fun z ↦ (D.parameterEvaluationFixedFibre_apply hP ψ Z c hψ f z).symm.trans ?_⟩
  exact (DFunLike.congr_fun hf z).trans (N.parameterEvaluationFixedFibre_apply hP χ Z c hχ id z)

/-- A compact comparison preserving evaluation has a two-sided inverse,
without any assumption on the relative positions of the parameters. -/
theorem compact_change_order (hc : N.parabolicData.compact.coordinate = D.parabolicData.compact.coordinate)
    (hN : N.MeetsCompact) (hD : D.MeetsCompact)
    (hχ : (χ.value : B) = 1) (hψ : (ψ.value : B) = 1) :
    letI := (X).coaction
    letI := (Y).coaction
    ∃ f : Hom ℂ A (X).V (Y).V, Function.Bijective f ∧
      ∀ v, D.parameterEvaluation hP ψ Z (f v) = N.parameterEvaluation hP χ Z v := by
  let _ := (X).coaction
  let _ := (Y).coaction
  obtain ⟨f,hf⟩ := N.lift_other_order D hP χ ψ Z hc hD hχ hψ
  obtain ⟨g,hg⟩ := D.lift_other_order N hP ψ χ Z hc.symm hN hψ hχ
  have h₁ : g.comp f = Hom.id ℂ A (X).V :=
    SectionFive.normalizedEvaluation_compact_injective N hP χ Z hN.1 (X).coaction _ _
      (fun z ↦ (hg (f z)).trans (hf z))
  have h₂ : f.comp g = Hom.id ℂ A (Y).V :=
    SectionFive.normalizedEvaluation_compact_injective D hP ψ Z hD.1 (Y).coaction _ _
      (fun z ↦ (hf (g z)).trans (hg z))
  have hl : Function.LeftInverse g f := fun z ↦ DFunLike.congr_fun h₁ z
  have hr : Function.RightInverse g f := fun z ↦ DFunLike.congr_fun h₂ z
  exact ⟨f, ⟨hl.injective,hr.surjective⟩,hf⟩

#print axioms compact_change_order
end ClassicalFPP.OrdinaryInduction.NormalizedData
