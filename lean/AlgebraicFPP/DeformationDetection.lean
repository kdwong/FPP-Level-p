import SharedGK.Modules.Basic
import AlgebraicFPP.NonzeroInducedEvaluation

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
set_option maxHeartbeats 275000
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

include hspan hi in
/-- Given (D1) and a nonzero deformation, some type in the tensor
product satisfies (D4) for every nonzero realization of the given
compact type. Regularity in (D5) must hold for that same type. -/
theorem deformation_detects_a_type
    (μ : CompactType A₀)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep (baseInd).coaction)) = 1)
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (α : RationalRepresentation A₀ W) (b : W →ₗ[ℂ] g)
    (hb : LinearMap.range b ⊔ P.inclusion.range.toSubmodule = ⊤) (hξ : ξ ≠ 0) :
    ∃ τ : CompactType A₀, τ.Occurs (directionTensor μ.action α) ∧
      ∀ j : IntertwiningMap (krep μ.action) (krep (baseInd).coaction), j ≠ 0 →
      (scalarDirection (ξ.comp ((splitComponent T D₀ hspan hi).comp b))
        ((atOne).comp j.toLinearMap)).comp
        (projectType K τ (directionTensor α μ.action)) ≠ 0 := by
  have hn := splitComponent_surjective T D₀ hspan hi b hb
  let z := ξ.comp ((splitComponent T D₀ hspan hi).comp b)
  have hz : z ≠ 0 := by
    intro e
    apply hξ
    apply LinearMap.ext
    intro x
    obtain ⟨w,rfl⟩ := hn x
    exact LinearMap.congr_fun e w
  haveI : Nontrivial (IntertwiningMap (krep μ.action) (krep (baseInd).coaction)) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hm]; exact Nat.one_pos)
  obtain ⟨j,hj⟩ := exists_ne (0 : IntertwiningMap (krep μ.action) (krep (baseInd).coaction))
  obtain ⟨τ,hτ,hj'⟩ := direction_detects_type K μ α z hz ((atOne).comp j.toLinearMap)
    (ordinary_evaluation_ne_zero K T hP Z D₀ ν₀ hspan μ j hj)
  exact ⟨τ,hτ,fun i hi' ↦ direction_of_multiplicity_one hm z (atOne) _ j i hi' hj'⟩

end ClassicalFPP.SectionThree
