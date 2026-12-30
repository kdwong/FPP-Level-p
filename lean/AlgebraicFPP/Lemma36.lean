import SharedGK.Modules.Basic
import AlgebraicFPP.CompactFibreAction
import AlgebraicFPP.RationalProjector
import ClassicalFPP.OrdinaryInductionAffineAction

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

/-- Lemma 3.6. The fibre at the identity of π(Y)j(w) is given by the
Levi action and the two scalar differentials, minus the compact action.
Here the decomposition of Y is written Y = X − W, with X parabolic
and W compact. The result holds for any compact submodule of the
adjoint representation, in particular the noncompact summand. -/
theorem lemma36
    (hspan : (par).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (α : RationalRepresentation A₀ W) (μ : RationalRepresentation A₀ U)
    (b : W →ₗ[ℂ] g) (j : U →ₗ[ℂ] (S).V)
    (hb : b.rTensor A ∘ₗ α.coact = P.adjoint.coact ∘ₗ b)
    (hj : j.rTensor A ∘ₗ μ.coact = (S).coact ∘ₗ j)
    (τ : CompactType A₀) :
    letI := μ
    let F := compactFibreAction (S) b j
    let φ := (ev).comp j
    let Ψ := (ev).comp F
    let p := projectType K τ (directionTensor α μ)
    let q := projectType K τ (S).coaction
    (∀ (w : W) (u : U) (X : par) (D : AlgebraicGroupLieAlgebra ℂ A),
      b w = X.val - P.inclusion D →
        Ψ (w ⊗ₜ[ℂ] u) = -φ (coactComponent (tangentFunctional A D) u) +
          Z.action (T.parabolicData.projection X) (φ u) +
          (T.halfDensity.differential X + χ.differential X) • φ u) ∧
    q.comp F = F.comp p ∧ (q.comp F ≠ 0 ↔ Ψ.comp p ≠ 0) := by
  intro F φ Ψ p q
  letI := μ
  have hF := compactFibreAction_equivariant (S) b j α μ hb hj
  refine ⟨?_,LinearMap.ext (projectType_natural K τ (directionTensor α μ) (S).coaction F hF),
    projectType_detect K τ (directionTensor α μ) (S).coaction F hF (ev)
      (T.parameterEvaluation_separating_compact_translates hP Z hspan
        K.complexPoints K.separating χ)⟩
  intro w u X D h
  change ev (compactFibreAction (S) b j (w ⊗ₜ[ℂ] u)) = _
  rw [compactFibreAction_tmul, h, map_sub, LinearMap.sub_apply, map_sub,
    T.parameterEvaluation_action hP χ Z, compactFibreAction_tangent (S) j μ hj]
  change Z.action (T.parabolicData.projection X) (φ u) +
      (T.halfDensity.differential X + χ.differential X) • φ u -
      φ (coactComponent (tangentFunctional A D) u) = _
  abel

end ClassicalFPP.SectionThree
