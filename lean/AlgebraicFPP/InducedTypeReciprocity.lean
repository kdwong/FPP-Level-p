import SharedGK.Modules.Basic
import AlgebraicFPP.OrdinaryDeformation
import ClassicalFPP.OrdinaryCompactMultiplicity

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
set_option maxHeartbeats 740000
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

include hspan hi in
/-- Evaluation at the identity identifies the compact multiplicities
at every parameter with one and the same space on the inducing Levi. -/
theorem ordinary_induced_multiplicity (μ : CompactType A₀) (t : ℂ) :
    Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep (indAt t).coaction)) =
    Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep (baseInd).coaction)) := by
  have hf (ν : Module.Dual ℂ a) :=
    T.parameterEvaluation_finrank hP (D₀.character ν) (D₀.compact_trivial ν) Z μ.action
      (T.compactEvaluation_bijective hP (D₀.character ν) Z hspan hi μ.action)
  exact (restrictionHomEquiv K.complexPoints K.separating μ.action
    (indAt t).coaction).finrank_eq.symm.trans <|
    (hf (ν₀ + t • ξ)).trans <| (hf ν₀).symm.trans
      (restrictionHomEquiv K.complexPoints K.separating μ.action (baseInd).coaction).finrank_eq

end ClassicalFPP.SectionThree
