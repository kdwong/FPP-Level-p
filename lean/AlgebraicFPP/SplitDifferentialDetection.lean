import SharedGK.Modules.Basic
import AlgebraicFPP.NoncompactProjection
import AlgebraicFPP.OrdinaryDeformation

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
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0,le_refl (0 : ℝ)⟩ : Ray)
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
    {γ : PairConjugation P} (K : CompactRealization A₀)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀
local notation:max "krep" c:max => ((pointRepresentation c).comp K.complexPoints)

open OrdinaryInduction
variable {B₀ l a : Type} [CommRing B₀] [HopfAlgebra ℂ B₀] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates B₀ l} [L.Presentation]
    (T : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (Z : ClassicalFPP.Representations.{0} L)
    [AddCommGroup a] [Module ℂ a]
    (D₀ : OrdinaryInduction.SplitData T a) (ν₀ ξ : Module.Dual ℂ a)
    (hspan : T.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi : ∀ X : T.parabolicData.parabolic, X.val ∈ P.inclusion.range →
      X ∈ T.parabolicData.parabolicPair.inclusion.range)

local notation "par" => T.parabolicData.parabolic
local notation:max "indAt" t:arg => ((T.parameterFunctor (D₀.character (ν₀ + t • ξ)) hP).obj Z)
local notation "baseInd" => ((T.parameterFunctor (D₀.character ν₀) hP).obj Z)
local notation "atOne" => (T.parameterEvaluation hP (D₀.character ν₀) Z)
local notation "ζ₀" => (splitMotion T D₀ ξ hspan hi)

/-- In (D4), the split component Yₐ is computed before compact induction.
The extension of the differential used in the ordinary compact family
has exactly this restriction. -/
theorem split_differential_detection
    (μ τ : CompactType A₀)
    (j : IntertwiningMap (krep μ.action) (krep (baseInd).coaction))
    {W₀ : Type} [AddCommGroup W₀] [Module ℂ W₀]
    (α : RationalRepresentation A₀ W₀)
    (b : W₀ →ₗ[ℂ] g) (hb : b.rTensor A ∘ₗ α.coact = P.adjoint.coact ∘ₗ b)
    (Yₐ : W₀ →ₗ[ℂ] a)
    (hY : ∀ w, ∃ X : par, (∃ d, b w = X.val - P.inclusion d) ∧ D₀.projection X = Yₐ w)
    (hD4 : (scalarDirection (ξ.comp Yₐ) ((atOne).comp j.toLinearMap)).comp
      (projectType K τ (directionTensor α μ.action)) ≠ 0) :
    ∃ x : isotypic (krep τ.action) (Representation.tprod (krep P.adjoint) (krep μ.action)),
      TensorProduct.lift ((ζ₀).smulRight ((atOne).comp j.toLinearMap)) x.val ≠ 0 := by
  have he : (ζ₀).comp b = ξ.comp Yₐ := by
    obtain ⟨hp,hk⟩ := splitMotion_spec T D₀ ξ hspan hi
    apply LinearMap.ext
    intro w
    obtain ⟨X,⟨d,hd⟩,hm⟩ := hY w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hd, map_sub, hk, sub_zero, hp, hm]
  exact adjoint_detection_of_noncompact K α b μ τ hb ζ₀ ((atOne).comp j.toLinearMap)
    (by rw [he]; exact hD4)

end ClassicalFPP.SectionThree
