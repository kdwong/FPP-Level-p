import SharedGK.Modules.Basic
import AlgebraicFPP.NoncompactDirection
import AlgebraicFPP.DeformationDetection

noncomputable section

set_option quotPrecheck false

open LieAlgebra CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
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
    [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
    {P₀ : CartanPair A₀ g₀} [R : P₀.pairCoordinates.Presentation]
    (K : CompactRealization A₀) (D : CompactWeightData P₀)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀
local notation:max "krep" c:max => ((pointRepresentation c).comp K.complexPoints)

open OrdinaryInduction
variable {B₀ l a : Type} [CommRing B₀] [HopfAlgebra ℂ B₀] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates B₀ l} [L.Presentation]
    (T : OrdinaryInduction.NormalizedData P₀.pairCoordinates L)
    (hP : EnvelopingCoaction.PreservesBracket P₀.pairCoordinates.adjoint)
    (Z : ClassicalFPP.Representations.{0} L)
    [AddCommGroup a] [Module ℂ a]
    (D₀ : OrdinaryInduction.SplitData T a) (ν₀ ξ : Module.Dual ℂ a)
    (hspan : T.parabolicData.parabolic.toSubmodule ⊔ P₀.pairCoordinates.inclusion.range.toSubmodule = ⊤)
    (hi : ∀ X : T.parabolicData.parabolic, X.val ∈ P₀.pairCoordinates.inclusion.range →
      X ∈ T.parabolicData.parabolicPair.inclusion.range)

local notation "par" => T.parabolicData.parabolic
local notation:max "indAt" t:arg => ((T.parameterFunctor (D₀.character (ν₀ + t • ξ)) hP).obj Z)
local notation "baseInd" => ((T.parameterFunctor (D₀.character ν₀) hP).obj Z)
local notation "atOne" => (T.parameterEvaluation hP (D₀.character ν₀) Z)

local notation "π" => (letI := P₀.adjoint; D.noncompact.instComodule)

include hspan hi in
/-- Under (D1) a nonconstant ray detects at least one neighbour.
The same neighbour works for all nonzero copies of the lowest type. -/
theorem deformation_detects_neighbor
    (μ : CompactType A₀)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep (baseInd).coaction)) = 1)
    (hξ : ξ ≠ 0) :
    ∃ τ : CompactType A₀, D.IsNeighbor μ τ ∧
      ∀ j : IntertwiningMap (krep μ.action) (krep (baseInd).coaction), j ≠ 0 →
      (scalarDirection (ξ.comp ((splitComponent T D₀ hspan hi).comp (noncompactDirection D)))
        ((atOne).comp j.toLinearMap)).comp
        (projectType K τ (directionTensor (π) μ.action)) ≠ 0 := by
  exact deformation_detects_a_type K T hP Z D₀ ν₀ ξ hspan hi μ hm
    (π) (noncompactDirection D) (noncompactDirection_span D) hξ

end ClassicalFPP.SectionThree
