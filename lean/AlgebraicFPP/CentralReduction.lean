import AlgebraicFPP.CentralLeadingTerm
import AlgebraicFPP.CharacterRemainder

/-! Reduction of invariant enveloping operators to the center, by induction on the filtration. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open UniversalEnvelopingAlgebra
variable {g k : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing k] [LieAlgebra ℂ k]
  (j : k →ₗ⁅ℂ⁆ g) (ζ : k → ℂ)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "Z" => Subalgebra.center ℂ (U)
local notation "i₀" => UniversalEnvelopingAlgebra.ι ℂ
local notation "L₀" => UniversalEnvelopingAlgebra.lift ℂ
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct
local notation "I₀" => compactCharacterIdeal j ζ
local notation "J₀" => Submodule.restrictScalars ℂ (I₀)
local notation "F₋" n:arg => pbwFiltrationPrevious ℂ g n
local notation "F₊" n:arg => pbwFiltration ℂ g n
variable [FiniteDimensional ℂ g] (p : Submodule ℂ g)
  (hp : IsCompl p j.range.toSubmodule)
  (B : LinearMap.BilinForm ℂ g) (hB : B.Nondegenerate)
  (hb : ∀ X u v : g, B ⁅X,u⁆ v = -B u ⁅X,v⁆)
  (hs : ∀ x y, B x y = B y x)
  (ho : ∀ Y ∈ p, ∀ X, B Y (j X) = 0)
  (he : InvariantExtension j p)

include hp hB hb hs ho he in
theorem central_of_extension (hsp : CharacterIdealSplits j ζ) : CentralModuloCharacter j ζ := by
  let Q (x : U) := (∀ X, Commute (i₀ (j X)) x) → ∃ z : Z, x-z.val ∈ I₀
  have step (n : ℕ) (ih : ∀ w ∈ F₋ n, Q w) (u : U) (hu : u ∈ F₊ n) : Q u := by
    intro hc
    obtain ⟨z,hz⟩ := central_leading_term j ζ p hp B hB hb hs ho he n u hu hc
    obtain ⟨w,hw,hw',hr⟩ := commuting_remainder j ζ hsp n u hc z hz
    obtain ⟨t,ht⟩ := ih w hw hw'
    refine ⟨z+t,?_⟩
    change u - (z.val+t.val) ∈ I₀
    have h := (I₀).add_mem hr ht
    rwa [sub_add_sub_cancel,← sub_add_eq_sub_sub] at h
  have hall (n : ℕ) : ∀ u ∈ F₊ n, Q u := by
    induction n with
    | zero =>
      apply step
      intro w hw
      rw [pbwFiltrationPrevious_zero,Submodule.mem_bot] at hw
      subst w
      intro _
      exact ⟨0,by change (0 : U) - 0 ∈ I₀; rw [sub_zero]; exact (I₀).zero_mem⟩
    | succ n ih => exact step (n+1) ih
  intro u
  obtain ⟨n,hn⟩ := exists_mem_pbwFiltration ℂ g u
  exact hall n u hn

end ClassicalFPP.ABPTV
