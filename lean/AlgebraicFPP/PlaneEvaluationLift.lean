import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOrientationFull
import ClassicalFPP.OrdinaryCompactFixedFibre

/-! The evaluation map for a product of linear groups, before imposing
the equality of two component signs. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]


namespace Orientation
open TauCeti.Comodule
variable (N : NormalizedData P M)
    (hb : EnvelopingCoaction.PreservesBracket P.adjoint)
    (Z : Representations.{0} M)
    (ν : PairCharacter N.parabolicData.parabolicPair)
local notation "D" => N.parabolicData
local notation "S" => (N.parameterFunctor ν hb).obj Z
local notation "Y" => pairCharacterTwist ν (N.inflationFunctor.obj Z)
local notation "ev" => N.parameterEvaluation hb ν Z

theorem admissible (hν : ν.value.val = 1)
    (hp : (D).parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hf : FiniteTypeMultiplicities Z.coaction) : FiniteTypeMultiplicities (S).coaction := by
  intro n c _
  let _ := c
  let _ := (S).coaction
  let d : TauCeti.Comodule ℂ B (Fin n → ℂ) := Corestrict (D).compact.coordinate.toCoalgHom
  let _ := d
  let _ := Z.coaction
  let _ : Module.Finite ℂ (Hom ℂ B (Fin n → ℂ) Z.V) := finite_hom_finite_source Z.coaction hf _ d
  let _ : AddCommGroup (Hom ℂ B (Fin n → ℂ) Z.V) := Module.addCommMonoidToAddCommGroup ℂ
  let j : Hom ℂ A (Fin n → ℂ) (S).V →ₗ[ℂ] Hom ℂ B (Fin n → ℂ) Z.V := N.parameterEvaluationFixedFibre hb ν Z c hν
  refine Module.Finite.of_injective j ?_
  intro i k h
  apply N.parameterEvaluationCompactHom_injective hb ν Z hp c
  let _ := (Y).coaction
  apply Hom.ext
  intro u
  change (ev) (i u) = (ev) (k u)
  rw [← N.parameterEvaluationFixedFibre_apply hb ν Z c hν,
    ← N.parameterEvaluationFixedFibre_apply hb ν Z c hν]
  exact DFunLike.congr_fun h u

theorem compact_lift (hν : ν.value.val = 1) (q : B →ₐ[ℂ] ℂ) :
    ∃ a : End ℂ (S).V, ∀ v, atPoint q Z.coaction ((ev) v) = (ev) (a v) := by
  have h := (intertwinesRestriction_iff_inducingPoints hM.separates (D).compact.coordinate
    (D).parabolic.incl (X := (S)) (W := (Y)) (ev)).mp (N.parameterEvaluation_intertwinesRestriction hb ν Z)
  refine ⟨atPoint (q.comp (D).compact.coordinate.toAlgHom) (S).coaction, fun v ↦ ?_⟩
  have e := h.2 q v
  have h₀ : (Y).coaction = Z.coaction := N.parameterFibre_coaction_eq ν Z hν
  rw [h₀] at e
  exact e

theorem lie_lift (hs : Function.Surjective (D).projection) (z : m) :
    ∃ a : End ℂ (S).V, ∀ v, Z.action z ((ev) v) = (ev) (a v) := by
  obtain ⟨y,rfl⟩ := hs z
  refine ⟨(S).action y.val - (N.halfDensity.differential y + ν.differential y) •
    (LinearMap.id : End ℂ (S).V), fun v ↦ ?_⟩
  rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,
    N.parameterEvaluation_action,add_sub_cancel_right]

#print axioms admissible
#print axioms compact_lift
#print axioms lie_lift
end Orientation
end ClassicalFPP.SectionSeven
