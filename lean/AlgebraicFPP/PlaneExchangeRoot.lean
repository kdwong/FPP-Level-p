import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRemainingFactors

import AlgebraicFPP.PlaneExchangeRetention
import AlgebraicFPP.PlaneAngularBottom

/-! The exchange on the trial type from the lowest weights of the coarser Levi. -/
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


variable {ι : Type} [Fintype ι] (u : ι → Fin r) (𝔞 : Submodule ℂ g) (𝔰 : Submodule ℂ m)
local notation "T₀" => fun n ↦ (J₀).action ((R₀) n)
local notation "T₁" => fun n ↦ D.action (L₀.inclusion (T n))
local notation "S₀" => ((J₀).action '' (𝔞 : Set g))
local notation "S₁" => (D.action '' (𝔰 : Set m))
local notation "S" => LinearMap.ker (linearMap R₁)

theorem exchange
    (hx : Planes m₀ l x h) (J : FirstDegree l x h j) (hv : 0 ≤ b)
    (hd : i ≠ k) (hk : l k ≤ l i) (hy : 0 ≤ y) (hc : Crossing l x h b i k y)
    (hS : Strings l (fun n ↦ D.action (L₀.inclusion (T n))))
    (hr : LinearMap.range F₀.parabolicData.radicalEmbedding = positiveAdjointSpace H.val)
    (hq : F₀.parabolicData.parabolic = nonnegativeAdjointSubalgebra H.val)
    (hD : D.action (F₀.parabolicData.projection H) = 0)
    (hχ : χ.differential H = 2*(y:ℂ)) (hχ' : (χ.value:B) = 1)
    (hI : D.IsIrreducible)
    (hsplit : SeparatePlanes L₀ 𝔰 (fun n ↦ L₀.inclusion (T (u n))))
    (hC : Compatible F₀ (T ∘ u) 𝔞 𝔰) (hm : ∀ n, (R₀) (u n) ∈ 𝔞)
    (h₀ : y = 0 → Function.Injective (linearMap R₁))
    (hblock : ∀ a, ∃ B₀ : Placement H.val (R₀) a i k,
      B₀.emb X ∈ A₀.inclusion.range ∧ B₀.emb U ∈ A₀.inclusion.range ∧
      (∀ Z ∈ 𝔞, ∀ W, ⁅Z,B₀.emb W⁆ = 0) ∧
      (0 < y → ∀ (s t : ℤ) (z : ι → ℤ), Least (T₁) u i k s t z →
        ∀ v : (J₀).V, High ((J₀).action.comp B₀.emb) s t v →
          (∀ n, (T₀) (u n) v = (z n:ℂ) • v) → linearMap R₁ v = 0 → v = 0))
    {Y₀ : Type} [AddCommGroup Y₀] [Module ℂ Y₀]
    (c : TauCeti.Comodule ℂ A Y₀) (hF : F₀.MeetsCompact)
    (hsup : WeightSpan l j (fun n ↦ rowAction c (tangentFunctional A
      (F₀.parabolicData.compact.tangent (T n))))) :
    Detects c R₁ := by
  apply on_bottom F₀ hb χ D T R₁ u 𝔞 𝔰 c hF hχ' (fun n ↦ (hx.degrees n).1) hS hsup hsplit hC hm
  intro ht
  refine detects F₀ hb χ D T H R₁ hx J hv hd hk hy hc hS hr hq hD hχ hχ' ?_ c hF hsup
  intro a
  obtain ⟨B₀,hX,hU,hZ,hL⟩ := hblock a
  exact ⟨B₀,hX,hU,lowest_at F₀ hb χ D T H R₁ u 𝔞 𝔰 ht hI hF hχ' hS B₀ hZ h₀ hL⟩

#print axioms exchange
end PlaneExchange
end ClassicalFPP.SectionSeven
