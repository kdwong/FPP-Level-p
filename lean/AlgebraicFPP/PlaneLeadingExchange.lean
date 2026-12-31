import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneLeadingActions

/-! Restriction of the lowest-type normalization to the inducing rotations. -/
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
open PlaneRotation
open PlaneInduction
variable (F₀ : NormalizedData A₀ L₀)
    (hb : EnvelopingCoaction.PreservesBracket A₀.adjoint)
    (χ : PairCharacter F₀.parabolicData.parabolicPair) (D : Representations.{0} L₀)

local notation "J₀" => (F₀.parameterFunctor χ hb).obj D
local notation "ev₀" => F₀.parameterEvaluation hb χ D

variable {r : ℕ} {i k j : Fin r} {l : Fin r → ℕ}
    {x : Fin r → ℝ} {h y b : ℝ} {m₀ : ℕ}

open CompactPlane

variable (T : Fin r → AlgebraicGroupLieAlgebra ℂ B)
local notation "R₀" => fun n ↦ F₀.parabolicData.ambientPair.inclusion (T n)

variable (H : F₀.parabolicData.parabolic)
    {J₁ : Representations.{0} A₀} (R₁ : (F₀.parameterFunctor χ hb).obj D ⟶ J₁)



local notation "T₀" => fun n ↦ (J₀).action ((R₀) n)
local notation "T₁" => fun n ↦ D.action (L₀.inclusion (T n))
local notation "RT" => F₀.parabolicData.compact.tangent ∘ T

theorem minimum_action (hF : F₀.MeetsCompact) (hχ : (χ.value:B) = 1)
    (hs : Strings l (T₁)) {𝔞 : Submodule ℂ g}
    (h : LowestAction (RT) R₁ H.val i k 𝔞) :
    ∀ a, ∀ B₀ : Placement H.val (R₀) a i k,
      B₀.emb X ∈ A₀.inclusion.range → B₀.emb U ∈ A₀.inclusion.range →
      (∀ Z ∈ 𝔞, ∀ W, ⁅Z,B₀.emb W⁆ = 0) →
      ∀ (s t : ℤ) (z : ↥(others i k) → ℤ), Least (T₁) (fun n : ↥(others i k) ↦ n.val) i k s t z →
        ∀ v : (J₀).V, High ((J₀).action.comp B₀.emb) s t v →
          (∀ n, (T₀) (n:↥(others i k)).val v = (z n:ℂ) • v) → linearMap R₁ v = 0 → v = 0 := by
  have hi : (R₀) = fun n ↦ A₀.inclusion ((RT) n) :=
    funext fun n ↦ DFunLike.congr_fun F₀.parabolicData.compact.inclusion_eq (T n)
  unfold LowestAction at h
  rw [←hi] at h
  exact fun a B₀ hX hU hZ s t z h' ↦ h a B₀ hX hU hZ s t z
    (exchange_minimum F₀ hb χ D T hF hχ hs h')

#print axioms minimum_action
end PlaneExchange
end ClassicalFPP.SectionSeven
