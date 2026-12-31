import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRemainingFactors

import AlgebraicFPP.PlaneEndLowest

/-! Normalization on the full Levi at the short end. -/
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
open PlaneRotation SpinClifford
open PlaneInduction
variable (F₀ : NormalizedData A₀ L₀)
    (hb : EnvelopingCoaction.PreservesBracket A₀.adjoint)
    (χ : PairCharacter F₀.parabolicData.parabolicPair) (D : Representations.{0} L₀)

local notation "J₀" => (F₀.parameterFunctor χ hb).obj D
local notation "ev₀" => F₀.parameterEvaluation hb χ D

variable {r : ℕ} {i k j : Fin r} {l : Fin r → ℕ}
    {x : Fin r → ℝ} {h y : ℝ} {b : ℕ}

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

variable {I : Type} [Fintype I] {X : Type} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] {F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X}
    {U : Finset I} {E : g} {K : I → I → g} {θ : ℂ}

theorem retain_end (h : Remainder F₀ D T u 𝔞 𝔰 l) (hD : D.IsIrreducible)
    (hF : F₀.MeetsCompact) (hχ : (χ.value:B) = 1)
    (hs : Strings l (T₁)) (hn : 0 < b)
    (hc : ∀ Z ∈ 𝔞, ⁅Z,E⁆ = 0)
    (hk : ∀ Z ∈ 𝔞, ∀ s ∈ U, ∀ t ∈ U, s ≠ t → ⁅Z,K s t⁆ = 0)
    (hmin : ∀ (q : ℝ) (z : ι → ℤ), LeastSpin (T₁) u i b q z →
      ∀ p : X →ₗ[ℂ] (J₀).V, Row F U ((J₀).action E) (fun s t ↦ (J₀).action (K s t)) θ (q:ℂ) p →
        (∀ n s, (T₀) (u n) (p s) = (z n:ℂ) • p s) →
        (∀ s, linearMap R₁ (p s) = 0) → p = 0) :
    Retains (S) F U ((J₀).action E) (fun s t ↦ (J₀).action (K s t)) θ (l i) b := by
  obtain ⟨a₀,hf⟩ := Remainder.angular F₀ hb χ D T u 𝔞 𝔰 h hD hF hχ
  have hm : ∀ A ∈ S₀, PreservesRow (S) U ((J₀).action E)
      (fun s t ↦ (J₀).action (K s t)) A := by
    rintro _ ⟨Z,hZ,rfl⟩
    exact ⟨homogeneous R₁ Z,commute_of_bracket (J₀) (hc _ hZ),fun s hs t ht hst ↦
      commute_of_bracket (J₀) (hk _ hZ s hs t ht hst)⟩
  exact retention hn hs a₀ hf (fun n ↦ hm _ ⟨_,h.contained n,rfl⟩) hm hmin

#print axioms retain_end
end PlaneEnd
end ClassicalFPP.SectionSeven
