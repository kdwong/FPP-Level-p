import AlgebraicFPP.InducedTypeReciprocity
import SharedGK.Modules.Basic
import AlgebraicFPP.DeformationAdmissibility
import AlgebraicFPP.AffineConstituentSelection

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
set_option maxHeartbeats 195000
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

include hspan hi in
/-- In (D1) the constituents at positive parameters need not be
specified. They are determined by the initial compact type. -/
theorem ordinary_constituent_family
    (ha : FiniteTypeMultiplicities Z.coaction)
    (μ : CompactType A₀)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep (baseInd).coaction)) = 1)
    (U : HC.{0} R.pair) (hs : Simple U) (hsub : GK.IsSubquotient U.obj (baseInd))
    (ho : μ.Occurs (inCoordinates R U).coaction) :
    ∃ J : Ray → HC.{0} R.pair, J zeroRay = U ∧ (∀ t, Simple (J t)) ∧
      (∀ t, GK.IsSubquotient (J t).obj (indAt (t.val : ℂ))) ∧
      (∀ t, μ.Occurs (inCoordinates R (J t)).coaction) := by
  have hzero : indAt (0 : ℂ) = baseInd := by simp only [zero_smul, add_zero]
  exact choose_ray_constituents K (baseInd) (fun t ↦ indAt t) hzero
    (admissible_deformation T hP Z D₀ ν₀ ξ hspan ha) μ
    (fun t ↦ (ordinary_induced_multiplicity K T hP Z D₀ ν₀ ξ hspan hi μ t).trans hm) U hs hsub ho

end ClassicalFPP.SectionThree
