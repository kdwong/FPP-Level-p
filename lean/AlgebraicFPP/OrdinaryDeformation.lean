import SharedGK.Modules.Basic
import AlgebraicFPP.CompactRealization
import AlgebraicFPP.OrdinaryImageReciprocity
import ClassicalFPP.OrdinaryInductionAffineAction
import ClassicalFPP.SectionFourTrivialFixedFibreAffineAction
import ClassicalFPP.PairHermitianDual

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

/-- The differential Y ↦ ξ(Yₐ) in the compact realization of ordinary induction. -/
def splitMotion : Module.Dual ℂ g :=
  (T.exists_splitDifferentialExtension D₀ ξ hspan hi).exists.choose

local notation "ζ₀" => (splitMotion T D₀ ξ hspan hi)

theorem splitMotion_spec :
    (∀ X : par, ζ₀ X.val = ξ (D₀.projection X)) ∧ (∀ D, ζ₀ (P.inclusion D) = 0) :=
  (T.exists_splitDifferentialExtension D₀ ξ hspan hi).exists.choose_spec

/-- Reality of the varying differential on the split component gives
reality of its extension by zero on the compact tangent algebra. -/
theorem splitMotion_real
    (hξ : ∀ X : par, ∃ Y : par, γ.lie X.val = Y.val ∧
      ξ (D₀.projection Y) = star (ξ (D₀.projection X))) :
    ∀ X : g, ζ₀ (γ.lie X) = star (ζ₀ X) := by
  obtain ⟨hp,hk⟩ := splitMotion_spec T D₀ ξ hspan hi
  intro X
  have hx : X ∈ (par).toSubmodule ⊔ P.inclusion.range.toSubmodule := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨x,hxp,_,⟨d,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  let x₀ : par := ⟨x,hxp⟩
  obtain ⟨y,hy,he⟩ := hξ x₀
  change ζ₀ (γ.lie (x₀.val + P.inclusion d)) = star (ζ₀ (x₀.val + P.inclusion d))
  rw [map_add, γ.inclusion, hy, map_add, map_add, hk, hk, add_zero, add_zero, hp, hp, he]

include K in
/-- Lemma 3.6 on a split line of a normalized ordinary induction.
The compact identifications and the moving Lie action are obtained
from compact reciprocity. The functional at the identity separates
vectors together with its compact translates. -/
theorem compact_picture_of_ordinary_induction :
    SectionFour.HasAffineNormalizedFamily T hP Z
      (fun t : ℂ ↦ D₀.character (ν₀ + t • ξ)) (D₀.character ν₀) ζ₀ ∧
    ∀ v, (∀ k, atOne ((krep (baseInd).coaction) k v) = 0) → v = 0 := by
  obtain ⟨hp,hk⟩ := splitMotion_spec T D₀ ξ hspan hi
  refine ⟨SectionFour.affineAction_of_fixedCompactFibre T hP Z _ _ ?_
    (D₀.compact_trivial ν₀) (fun _ ↦ D₀.compact_trivial _)
    (fun _ _ _ c ↦ T.compactEvaluation_bijective hP _ Z hspan hi c)
    (fun _ _ _ _ c ↦ T.compactEvaluation_bijective hP _ Z hspan hi c)
    hspan K.algebraicPoints ζ₀ hk ?_, ?_⟩
  · simp only [zero_smul, add_zero]
  · intro t X
    rw [D₀.differential, D₀.differential, hp, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, add_sub_cancel_left]
  · exact T.parameterEvaluation_separating_compact_translates hP Z hspan
      K.complexPoints K.separating (D₀.character ν₀)

end ClassicalFPP.SectionThree
