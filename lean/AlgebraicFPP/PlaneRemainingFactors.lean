import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOtherEvaluation
import AlgebraicFPP.PlaneWallCosts

/-! Rotation spaces in the kernel of an intertwiner of a coarser Levi. -/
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

/-- The remaining factors and the bottom angular degree of the inducing module. -/
structure Remainder (l : Fin r → ℕ) : Prop where
  split : SeparatePlanes L₀ 𝔰 (fun n ↦ L₀.inclusion (T (u n)))
  compatible : Compatible F₀ (T ∘ u) 𝔞 𝔰
  contained : ∀ n, (R₀) (u n) ∈ 𝔞
  bottom : ∃ a : Fin r → ℤˣ, ∃ f ∈ joint (T₁) (fun n ↦ (stringWeight l a 0 n:ℂ)), f ≠ 0

theorem Remainder.angular (h : Remainder F₀ D T u 𝔞 𝔰 l) (hD : D.IsIrreducible)
    (hF : F₀.MeetsCompact) (hχ : (χ.value:B) = 1) :
    ∃ a : Fin r → ℤˣ, Factors ((T₀) ∘ u) (S₀) ((T₁) ∘ u) (S₁)
      (fun t ↦ (stringWeight l a 0 (u t):ℂ)) := by
  obtain ⟨a,v,e,hv⟩ := h.bottom
  exact ⟨a, factors F₀ hb χ D (T ∘ u) 𝔞 𝔰 h.compatible hχ hF hD h.split
    ⟨v,(fun i ↦ e (u i)),hv⟩⟩

theorem homogeneous {V₀ V₁ : Representations.{0} A₀} (f : V₀ ⟶ V₁) (Z : g)
    (w : V₀.V) (h : w ∈ LinearMap.ker (linearMap f)) :
    V₀.action Z w ∈ LinearMap.ker (linearMap f) := by
  change linearMap f w = 0 at h
  exact ((morphism_intertwines f).1 Z w).trans (by rw [h,map_zero])

theorem commute_of_bracket (V₀ : Representations.{0} A₀)
    {Z U : g} (h : ⁅U,Z⁆ = 0) : Function.Commute (V₀.action Z) (V₀.action U) := by
  have hh := congrArg V₀.action h
  rw [LieHom.map_lie,Ring.lie_def,map_zero,sub_eq_zero] at hh
  exact fun v ↦ LinearMap.congr_fun hh.symm v

#print axioms Remainder.angular
end PlaneRotation
end ClassicalFPP.SectionSeven
