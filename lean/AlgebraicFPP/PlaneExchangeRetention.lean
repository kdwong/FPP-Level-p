import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRemainingFactors

import AlgebraicFPP.PlaneExchangeDetection
import AlgebraicFPP.PlaneExchangeLowest

/-! Normalization on the full Levi at an exchange of two planes. -/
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

theorem lowest_at (h : Remainder F₀ D T u 𝔞 𝔰 l) (hD : D.IsIrreducible)
    (hF : F₀.MeetsCompact) (hχ : (χ.value:B) = 1)
    (hs : Strings l (T₁))
    {a : Fin r → ℤˣ} (B₀ : Placement H.val (R₀) a i k)
    (hc : ∀ Z ∈ 𝔞, ∀ W, ⁅Z,B₀.emb W⁆ = 0)
    (h₀ : y = 0 → Function.Injective (linearMap R₁))
    (hn : 0 < y → ∀ (s t : ℤ) (z : ι → ℤ), Least (T₁) u i k s t z →
      ∀ v : (J₀).V, High ((J₀).action.comp B₀.emb) s t v →
        (∀ n, (T₀) (u n) v = (z n:ℂ) • v) → linearMap R₁ v = 0 → v = 0) :
    LowestAt F₀ hb χ D T H R₁ l i k y a B₀ := by
  refine ⟨h₀,?_⟩
  intro hy s t v hv he hl hz
  obtain ⟨a₀,hf⟩ := Remainder.angular F₀ hb χ D T u 𝔞 𝔰 h hD hF hχ
  have hm : ∀ A ∈ S₀, Preserves ((J₀).action.comp B₀.emb) (S) A := by
    rintro _ ⟨Z,hZ,rfl⟩
    exact ⟨homogeneous R₁ Z,fun W ↦ commute_of_bracket (J₀) (hc _ hZ W)⟩
  exact hv (retain hs a₀ hf (fun n ↦ hm _ ⟨_,h.contained n,rfl⟩) hm
    (hn hy s t) hl v he hz)

#print axioms lowest_at
end PlaneExchange
end ClassicalFPP.SectionSeven
