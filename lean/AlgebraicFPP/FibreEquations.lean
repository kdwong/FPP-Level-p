import SharedGK.Modules.Basic
import AlgebraicFPP.TransitionCoefficients
import AlgebraicFPP.Lemma36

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


include K in
/-- The three terms of Lemma 3.7 as linear maps on the full tensor
product. The compact correction is included in the half-density term. -/
theorem fibre_equation
    (hspan : (par).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (α : RationalRepresentation A₀ W) (μ : RationalRepresentation A₀ U)
    (b : W →ₗ[ℂ] g) (j : U →ₗ[ℂ] (S).V)
    (hb : b.rTensor A ∘ₗ α.coact = P.adjoint.coact ∘ₗ b)
    (hj : j.rTensor A ∘ₗ μ.coact = (S).coact ∘ₗ j)
    (τ : CompactType A₀)
    (m : W →ₗ[ℂ] par) (D : W →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ A)
    (hbw : ∀ w, b w = (m w).val - P.inclusion (D w)) :
    let r := (ev).comp j
    let M := inducingDirection
      (Z.action.toLinearMap.comp (T.parabolicData.projection.toLinearMap.comp m)) r
    let H := scalarDirection (T.halfDensity.differential.toLinearMap.comp m) r -
      (ev).comp (compactFibreAction (S) (P.inclusion.toLinearMap.comp D) j)
    let N := scalarDirection (χ.differential.toLinearMap.comp m) r
    (ev).comp (compactFibreAction (S) b j) = M + H + N := by
  intro r M H N
  apply TensorProduct.ext'
  intro w v
  have h := (lemma36 K T hP χ Z hspan α μ b j hb hj τ).1 w v (m w) (D w) (hbw w)
  rw [h]
  dsimp only [M, H, N]
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.sub_apply,
    inducingDirection_tmul, scalarDirection_tmul, scalarDirection_tmul]
  simp only [LinearMap.comp_apply, compactFibreAction_tmul, LieHom.coe_toLinearMap, add_smul,
    compactFibreAction_tangent (S) j μ hj, r]
  abel

end ClassicalFPP.SectionThree
