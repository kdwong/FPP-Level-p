import SharedGK.Modules.Basic
import AlgebraicFPP.FibreTransition
import AlgebraicFPP.OppositeCompactFibre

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
    {L : GKCoordinates B l} [L.Presentation]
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

local notation:max "krep" c:max => ((pointRepresentation c).comp K.complexPoints)

/-- Transition from one normalized induced module to another, in
the common compact realization. The compact picture is independent
of the choice of the intertwiner. -/
theorem lemma37_normalized
    (hspan : (par).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi : ∀ X : par, X.val ∈ P.inclusion.range →
      X ∈ T.parabolicData.parabolicPair.inclusion.range)
    (hspan' : (par').toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi' : ∀ X : par', X.val ∈ P.inclusion.range →
      X ∈ T'.parabolicData.parabolicPair.inclusion.range)
    (hc : T.parabolicData.compact.coordinate = T'.parabolicData.compact.coordinate)
    (ht : (χ.value : B) = 1) (ht' : (χ'.value : B) = 1)
    (α : RationalRepresentation A₀ W) (μ : RationalRepresentation A₀ U)
    (b : W →ₗ[ℂ] g) (j : U →ₗ[ℂ] (S).V) (j' : U →ₗ[ℂ] (S').V)
    (hb : b.rTensor A ∘ₗ α.coact = P.adjoint.coact ∘ₗ b)
    (hj : j.rTensor A ∘ₗ μ.coact = (S).coact ∘ₗ j)
    (hj' : j'.rTensor A ∘ₗ μ.coact = (S').coact ∘ₗ j')
    (τ : CompactType A₀)
    (hm : Module.finrank ℂ (Representation.IntertwiningMap (krep τ.action) (krep (S).coaction)) = 1)
    (f : (S) ⟶ (S')) (hf : ∀ v, Representations.linearMap f (j v) = j' v)
    (u κ : ℂ) (φ : W ⊗[ℂ] U →ₗ[ℂ] Z.V)
    (hφ : ∃ x : τ.isotypic (directionTensor α μ), φ x.val ≠ 0)
    (hplus : ∀ x ∈ τ.isotypic (directionTensor α μ),
      ev (compactFibreAction (S) b j x) = (u + κ) • φ x)
    (hminus : ∀ x ∈ τ.isotypic (directionTensor α μ),
      ev' (compactFibreAction (S') b j' x) = (u - κ) • φ x)
    (hreg : u + κ ≠ 0) :
    ∃ e : Representation.Equiv (krep (S).coaction) (krep (S').coaction),
      (∀ v, ev' (e v) = ev v) ∧
      ∀ v ∈ τ.isotypic (S).coaction,
        Representations.linearMap f v = ((u - κ) / (u + κ)) • e v := by
  obtain ⟨e,he⟩ := common_compact_fibre K T hP χ Z T' χ' hspan hi hspan' hi' hc ht ht'
  exact ⟨e,he,fibre_transition K (S) (S') (ev) (ev') e he
    (T'.parameterEvaluation_separating_compact_translates hP Z hspan'
      K.complexPoints K.separating χ') α μ b j j' hb hj hj' τ hm f hf u κ φ hφ hplus hminus hreg⟩

end ClassicalFPP.SectionThree
