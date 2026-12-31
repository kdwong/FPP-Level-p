import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneEvaluationRotation
import AlgebraicFPP.PlaneExchangeParabolic
import AlgebraicFPP.PlaneExchangeSpace
import ClassicalFPP.SectionSevenBranching

/-! Locating an exchange inside the intermediate Levi. -/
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
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {A₀ : GKCoordinates A g} [hP : A₀.Presentation] {L₀ : GKCoordinates B m} [hM : L₀.Presentation]

namespace PlaneExchange
open PlaneInduction
variable (F₀ : NormalizedData A₀ L₀)
    (hb : EnvelopingCoaction.PreservesBracket A₀.adjoint)
    (χ : PairCharacter F₀.parabolicData.parabolicPair) (D : Representations.{0} L₀)

local notation "J₀" => (F₀.parameterFunctor χ hb).obj D
local notation "ev₀" => F₀.parameterEvaluation hb χ D

variable {r : ℕ} {i k : Fin r} {a : Fin r → ℤˣ}

/-- The four-dimensional block is written in its oriented isotropic
basis. The remaining factors centralize the grading element. -/
structure Placement (H : g) (T : Fin r → g) (a : Fin r → ℤˣ) (i k : Fin r) where
  emb : Mat →ₗ⁅ℂ⁆ g
  injective : Function.Injective emb
  sign : ℂ
  order : sign = 1 ∨ sign = -1
  grading : H = emb (sign • M)
  supported : ∀ Y, ⁅H,Y⁆ ∈ LinearMap.range emb.toLinearMap
  first : T i = ((a i).val:ℂ) • emb h₁
  second : T k = ((a k).val:ℂ) • emb h₂
  other : ∀ n, n ≠ i → n ≠ k → ∀ X, ⁅T n,emb X⁆ = 0

variable {H : g} {T : Fin r → g}

theorem Placement.rotation (B₀ : Placement H T a i k) (W : Representations.{0} A₀) :
    Circles (fun n ↦ W.action (T n)) (W.action.comp B₀.emb) a i k := by
  refine ⟨by rw [B₀.first,map_smul];rfl,by rw [B₀.second,map_smul];rfl,?_⟩
  intro n hi hk
  have e (Y : Mat) : Function.Commute (W.action (T n)) (W.action (B₀.emb Y)) := by
    have h := congrArg W.action (B₀.other n hi hk Y)
    rw [LieHom.map_lie,Ring.lie_def,map_zero,sub_eq_zero] at h
    exact fun x ↦ LinearMap.congr_fun h x
  exact ⟨e X,e U⟩

theorem evaluation_placed (H₀ : F₀.parabolicData.parabolic)
    (hr : LinearMap.range F₀.parabolicData.radicalEmbedding = positiveAdjointSpace H₀.val)
    (hp : F₀.parabolicData.parabolic = nonnegativeAdjointSubalgebra H₀.val)
    (hD : D.action (F₀.parabolicData.projection H₀) = 0)
    (u : ℂ) (hχ : χ.differential H₀ = 2*u) (B₀ : Placement H₀.val T a i k) :
    Evaluation ((J₀).action.comp B₀.emb) (ev₀) B₀.sign u := by
  obtain ⟨hrk,hc⟩ := exchange_space H₀.val _ B₀.order B₀.emb B₀.injective B₀.grading B₀.supported
  refine exchange_evaluation F₀ hb χ D H₀ hr B₀.emb B₀.sign u B₀.grading hp B₀.order hc ?_ hD hχ
  rw [(LinearEquiv.ofInjective F₀.parabolicData.radicalEmbedding
    F₀.parabolicData.radical_injective).finrank_eq,hr]
  exact hrk

#print axioms Placement.rotation
#print axioms evaluation_placed
end PlaneExchange
end ClassicalFPP.SectionSeven
