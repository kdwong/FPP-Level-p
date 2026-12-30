import SharedGK.Modules.Basic
import AlgebraicFPP.NormalizedFibreTransition
import AlgebraicFPP.OppositeDirections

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

/-- Lemma 3.7 for opposite normalized inductions. The inducing term
vanishes on the detecting type. The two remaining terms are prescribed
multiples of a common map whose restriction to that type is nonzero. -/
theorem lemma37_opposite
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
    (m : W →ₗ[ℂ] par) (D : W →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ A)
    (hbw : ∀ w, b w = (m w).val - P.inclusion (D w))
    (m' : W →ₗ[ℂ] par')
    (hbw' : ∀ w, b w = (m' w).val - P.inclusion (-D w))
    (hM : ∀ w, T'.parabolicData.projection (m' w) = T.parabolicData.projection (m w))
    (hρ : ∀ w, T'.halfDensity.differential (m' w) = -T.halfDensity.differential (m w))
    (hν : ∀ w, χ'.differential (m' w) = χ.differential (m w))
    (hr : (ev').comp j' = (ev).comp j)
    (hm : Module.finrank ℂ (Representation.IntertwiningMap (krep τ.action) (krep (S).coaction)) = 1)
    (f : (S) ⟶ (S')) (hf : ∀ v, Representations.linearMap f (j v) = j' v)
    (u κ : ℂ) (φ : W ⊗[ℂ] U →ₗ[ℂ] Z.V)
    (hφ : ∃ x : τ.isotypic (directionTensor α μ), φ x.val ≠ 0)
    (hreg : u + κ ≠ 0) :
    let r := (ev).comp j
    let M := inducingDirection
      (Z.action.toLinearMap.comp (T.parabolicData.projection.toLinearMap.comp m)) r
    let H := scalarDirection (T.halfDensity.differential.toLinearMap.comp m) r -
      (ev).comp (compactFibreAction (S) (P.inclusion.toLinearMap.comp D) j)
    let N := scalarDirection (χ.differential.toLinearMap.comp m) r
    (∀ x ∈ τ.isotypic (directionTensor α μ), M x = 0) →
    (∀ x ∈ τ.isotypic (directionTensor α μ), H x = κ • φ x) →
    (∀ x ∈ τ.isotypic (directionTensor α μ), N x = u • φ x) →
    ∃ e : Representation.Equiv (krep (S).coaction) (krep (S').coaction),
      (∀ v, ev' (e v) = ev v) ∧
      ∀ v ∈ τ.isotypic (S).coaction,
        Representations.linearMap f v = ((u - κ) / (u + κ)) • e v := by
  intro r M H N h₁ h₂ h₃
  obtain ⟨hp,hn⟩ := projected_directions (τ.isotypic (directionTensor α μ))
    _ _ M H N φ u κ
    (fibre_equation K T hP χ Z hspan α μ b j hb hj τ m D hbw)
    (opposite_directions K T hP χ Z T' χ' hspan' α μ b j j' hb hj hj' τ m D m'
      hbw' hM hρ hν hr) h₁ h₂ h₃
  exact lemma37_normalized K T hP χ Z T' χ' hspan hi hspan' hi' hc ht ht'
    α μ b j j' hb hj hj' τ hm f hf u κ φ hφ hp hn hreg

end ClassicalFPP.SectionThree
