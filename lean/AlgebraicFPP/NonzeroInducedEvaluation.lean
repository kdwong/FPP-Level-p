import SharedGK.Modules.Basic
import AlgebraicFPP.DetectingDirection
import AlgebraicFPP.SplitComponent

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

variable {W : Type} [AddCommGroup W] [Module ℂ W] (b : W →ₗ[ℂ] (ℂ ⊗[ℝ] g₀))

include hspan hi in
/-- Every split direction has a representative in any subspace
which, together with the compact tangent algebra, spans the Lie algebra. -/
theorem splitComponent_surjective
    (hb : LinearMap.range b ⊔ P.inclusion.range.toSubmodule = ⊤) :
    Function.Surjective ((splitComponent T D₀ hspan hi).comp b) := by
  intro y
  obtain ⟨X,hX⟩ := D₀.projection_surjective y
  have hx : X.val ∈ LinearMap.range b ⊔ P.inclusion.range.toSubmodule := by
    rw [hb]
    exact Submodule.mem_top
  obtain ⟨x,⟨w,rfl⟩,v,⟨d,rfl⟩,he⟩ := Submodule.mem_sup.mp hx
  obtain ⟨Y,⟨e,hy⟩,hq⟩ := splitComponent_spec T D₀ hspan hi (b w)
  refine ⟨w,hq.symm.trans (Eq.trans ?_ hX)⟩
  exact splitComponent_eq T D₀ hspan hi (b w) Y X e d hy (eq_sub_iff_add_eq.mpr he)

include hspan in
/-- Evaluation at the identity is nonzero on every nonzero
copy of a compact type in the induced module. -/
theorem ordinary_evaluation_ne_zero (μ : CompactType A₀)
    (j : IntertwiningMap (krep μ.action) (krep (baseInd).coaction)) (hj : j ≠ 0) :
    (atOne).comp j.toLinearMap ≠ 0 :=
  evaluation_on_type_ne_zero (atOne)
    (T.parameterEvaluation_separating_compact_translates hP Z hspan
      K.complexPoints K.separating (D₀.character ν₀)) j hj

end ClassicalFPP.SectionThree
