import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneLeadingActions

/-! The lowest-type comparison for the odd spin row in the relative parabolic. -/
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

namespace PlaneEnd
open PlaneInduction CompactPlane SpinClifford
variable (F₀ : NormalizedData A₀ L₀)
    (hb : EnvelopingCoaction.PreservesBracket A₀.adjoint)
    (χ : PairCharacter F₀.parabolicData.parabolicPair) (D : Representations.{0} L₀)

local notation "J₀" => (F₀.parameterFunctor χ hb).obj D
local notation "ev₀" => F₀.parameterEvaluation hb χ D


variable {I : Type} [Fintype I] {X Y V : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
    {u : V} {r : ℕ} {l : Fin r → ℕ} {j : Fin r}
    (C : EvenRow (increment l j) u) (e : PairedAxes r I)
    (f : V →ₗ[ℂ] X →ₗ[ℂ] Y)
    {F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X}
    {θ x : ℂ} {b : ℕ}
    (T : Fin r → AlgebraicGroupLieAlgebra ℂ B)
    (H : F₀.parabolicData.parabolic)
    {J₁ : Representations.{0} A₀} (R₁ : (F₀.parameterFunctor χ hb).obj D ⟶ J₁)
    (A₁ : AlgebraicGroupLieAlgebra ℂ A) (B₁ : I → I → AlgebraicGroupLieAlgebra ℂ A)
    (c : TauCeti.Comodule ℂ A Y)

local notation "A₂" => A₀.inclusion A₁
local notation "B₂" => fun i j ↦ A₀.inclusion (B₁ i j)
local notation "δ" => fun t ↦ rowAction c (tangentFunctional A t)

open OrdinaryGrading Axes

open PlaneRotation
variable {i : Fin r}
local notation "r₀" => fun n ↦ F₀.parabolicData.ambientPair.inclusion (T n)
local notation "T₁" => fun n ↦ D.action (L₀.inclusion (T n))
local notation "RT" => F₀.parabolicData.compact.tangent ∘ T

theorem minimum_action (hF : F₀.MeetsCompact) (hχ : (χ.value:B) = 1)
    (hs : Strings l (T₁))
    (h : LowestAction (RT) R₁ (A₂) (B₂) F (endAxes e i) θ b i) :
    ∀ (a : ℤˣ) (q : ℝ) (z : ↥(others i i) → ℤ), LeastSpin (T₁) (fun n : ↥(others i i) ↦ n.val) i b q z →
      ∀ p : X →ₗ[ℂ] (J₀).V, Row F (endAxes e i) ((J₀).action (A₂))
        (actionK (J₀).action (B₂)) (a.val*θ) (q:ℂ) p →
        (∀ n s, (J₀).action ((r₀) (n:↥(others i i)).val) (p s) = (z n:ℂ) • p s) →
        (∀ s, linearMap R₁ (p s) = 0) → p = 0 := by
  intro a q z hz p hp he
  refine h a q z (odd_minimum F₀ hb χ D T hF hχ hs hz) p hp ?_
  intro n v
  have hi : (r₀) n.val = A₀.inclusion ((RT) n.val) :=
    DFunLike.congr_fun F₀.parabolicData.compact.inclusion_eq (T n.val)
  exact (congrArg (fun Y ↦ (J₀).action Y (p v)) hi.symm).trans (he n v)

#print axioms minimum_action
end PlaneEnd
end ClassicalFPP.SectionSeven
