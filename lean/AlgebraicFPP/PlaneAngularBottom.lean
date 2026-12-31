import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRemainingFactors
import AlgebraicFPP.PlaneRootDetection

/-! The bottom angular degree forced by a nonzero compact coefficient. -/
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

namespace PlaneRotation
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


variable {ι : Type} (u : ι → Fin r) (𝔞 : Submodule ℂ g) (𝔰 : Submodule ℂ m)
local notation "T₀" => fun n ↦ (J₀).action ((R₀) n)
local notation "T₁" => fun n ↦ D.action (L₀.inclusion (T n))
local notation "S₀" => ((J₀).action '' (𝔞 : Set g))
local notation "S₁" => (D.action '' (𝔰 : Set m))
local notation "S" => LinearMap.ker (linearMap R₁)

theorem on_bottom {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (c : TauCeti.Comodule ℂ A Y) (hF : F₀.MeetsCompact)
    (hχ : (χ.value:B) = 1)
    (hl : ∀ i, 2 ≤ l i) (hs : Strings l (T₁))
    (hsup : WeightSpan l j (fun n ↦ rowAction c (tangentFunctional A
      (F₀.parabolicData.compact.tangent (T n)))))
    (hsplit : SeparatePlanes L₀ 𝔰 (fun n ↦ L₀.inclusion (T (u n))))
    (hC : Compatible F₀ (T ∘ u) 𝔞 𝔰) (hm : ∀ n, (R₀) (u n) ∈ 𝔞)
    (he : Remainder F₀ D T u 𝔞 𝔰 l → Detects c R₁) :
    Detects c R₁ := by
  let _ := c
  let _ := (J₀).coaction
  intro p hp
  let f := (ev₀).comp p.toLinearMap
  by_cases hf : f = 0
  · exact zero_of_fibre c F₀ hb χ D hF p (fun v ↦ LinearMap.congr_fun hf v)
  have e (n) (y : Y) : (T₁) n (f y) = f (rowAction c (tangentFunctional A
      (F₀.parabolicData.compact.tangent (T n))) y) := by
    dsimp only [f,LinearMap.comp_apply]
    rw [PlaneInduction.rotation F₀ hb χ D hχ (T n),
      DFunLike.congr_fun F₀.parabolicData.compact.inclusion_eq (T n),
      LieHom.comp_apply,(J₀).differential]
    exact congrArg (ev₀) (differential_natural _ p y)
  obtain ⟨a,v,hv,hv'⟩ := hsup.detect hl f hf e hs
  obtain ⟨a',n,L,hL,hL'⟩ := hs (f v) hv
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero ℂ hL
  refine he ⟨hsplit,hC,hm,a,g.comp L,?_,fun eq ↦ hg (LinearMap.congr_fun eq (f v))⟩ p hp
  intro i w
  have eq := hL' i (f v)
  rw [e,hv',map_smul,map_smul] at eq
  rw [LinearMap.comp_apply,hL',map_smul,smul_eq_mul,← smul_left_injective ℂ hL eq]
  rfl

#print axioms on_bottom
end PlaneRotation
end ClassicalFPP.SectionSeven
