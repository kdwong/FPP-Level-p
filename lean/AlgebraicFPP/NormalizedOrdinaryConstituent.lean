import AlgebraicFPP.InducedTypeReciprocity
import SharedGK.Modules.Basic
import AlgebraicFPP.SelectedTypeNormalization
import AlgebraicFPP.OrdinaryDeformation
import AlgebraicFPP.SortingMultiplicity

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
local notation "ζ₀" => (splitMotion T D₀ ξ hspan hi)

include hspan hi in
/-- The line of split characters does not change the compact
multiplicity in the induced module. Hence the prescribed type
occurs once in any selected constituent on the line. -/
theorem ordinary_line_occurs_once (μ : CompactType A₀)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep (baseInd).coaction)) = 1)
    (t : ℂ) (J : HC.{0} R.pair) (hsub : GK.IsSubquotient J.obj (indAt t))
    (ho : μ.Occurs (inCoordinates R J).coaction) :
    μ.OccursOnce (inCoordinates R J).coaction := by
  exact selected_occurs_once K (indAt t) J hsub μ ho
    ((ordinary_induced_multiplicity K T hP Z D₀ ν₀ ξ hspan hi μ t).trans hm)

include hspan hi in
/-- Each Hermitian constituent on the line has a normalization positive
on the whole prescribed isotypic space. -/
theorem ordinary_positive_choice
    (hreal : γ.coordinate = CoordinateConjugation.complexification A₀)
    (μ : CompactType A₀)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep (baseInd).coaction)) = 1)
    (t : ℂ) (J : HC.{0} R.pair) (hs : Simple J)
    (hsub : GK.IsSubquotient J.obj (indAt t))
    (ho : μ.Occurs (inCoordinates R J).coaction)
    (hG : ∃ G : (inCoordinates (P := P) R J).InvariantHermitianForm γ,
      G.toForm.Nondegenerate) :
    ∃ H : (inCoordinates (P := P) R J).InvariantHermitianForm γ,
      ∀ v ∈ μ.isotypic (inCoordinates R J).coaction, v ≠ 0 → 0 < (H.toForm v v).re := by
  obtain ⟨G,hg⟩ := hG
  have h₁ := ordinary_line_occurs_once K T hP Z D₀ ν₀ ξ hspan hi μ hm t J hsub ho
  obtain ⟨H,_,_,hp⟩ := G.normalize_on_simple_type (CompactFactor.real_family K γ hreal)
    ((inCoordinates_simple R J).mp hs) hg μ ho h₁
  exact ⟨H,hp⟩

end ClassicalFPP.SectionThree
