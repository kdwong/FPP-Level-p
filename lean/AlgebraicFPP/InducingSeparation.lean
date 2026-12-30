import AlgebraicFPP.InducingLeadingTerm
import AlgebraicFPP.CharacterRemainder

/-! Separation of operators modulo the compact character ideal by the ordinary inducing family. -/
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
variable {ι : Type*} [Fintype ι] (φ : (ι → ℂ) →ₗ[ℂ] g)
  (hφ : ∀ y, φ y ∈ p) (hst : ∀ Y : k, ∀ X ∈ p, ⁅j Y,X⁆ ∈ p)
  (w : ι → ℂ) (hr : ∀ X ∈ p, ∃ y, ∃ A : k, X = φ y + ⁅j A,φ w⁆)

include hp hB hb hs ho hφ hst hr in
/-- If the parameter directions form a regular section, all real inducing
lines together detect a compact-invariant operator modulo the left ideal
of the prescribed compact character. -/
theorem inducing_separation (hsp : CharacterIdealSplits j ζ)
    (u : U) (hc : ∀ X, Commute (i₀ (j X)) u)
    (hv : ∀ x : ι → ℝ, ∃ Ω, IsInducingLine j ζ (B (φ (fun i ↦ (x i:ℂ)))) Ω ∧
      ∀ t, Ω t u = 0) :
    u ∈ I₀ := by
  let Q (v : U) := (∀ X, Commute (i₀ (j X)) v) →
    (∀ x : ι → ℝ, ∃ Ω, IsInducingLine j ζ (B (φ (fun i ↦ (x i:ℂ)))) Ω ∧
      ∀ t, Ω t v = 0) → v ∈ I₀
  have step (n : ℕ) (ih : ∀ v ∈ F₋ n, Q v) (v : U) (hm : v ∈ F₊ n) : Q v := by
    intro hcomm hvan
    have h := inducing_leading_term j ζ p hp B hB hb hs ho φ hφ hst w hr n v hm hcomm hvan
    obtain ⟨z,hz,hz',he⟩ := commuting_remainder j ζ hsp n v hcomm 0
      (by change v - 0 ∈ _; rwa [sub_zero])
    change v - 0 - z ∈ I₀ at he
    rw [sub_zero] at he
    have hzI : z ∈ I₀ := by
      apply ih z hz hz'
      intro x
      obtain ⟨Ω,hΩ,hv'⟩ := hvan x
      refine ⟨Ω,hΩ,fun t ↦ ?_⟩
      have hi := hΩ.vanishes _ he t
      rw [map_sub,hv' t,zero_sub,neg_eq_zero] at hi
      exact hi
    exact ((I₀).sub_mem_iff_left hzI).mp he
  have hall (n : ℕ) : ∀ v ∈ F₊ n, Q v := by
    induction n with
    | zero =>
      apply step
      intro v h _ _
      rw [pbwFiltrationPrevious_zero,Submodule.mem_bot] at h
      subst v
      exact (I₀).zero_mem
    | succ n ih => exact step (n+1) ih
  obtain ⟨n,hn⟩ := exists_mem_pbwFiltration ℂ g u
  exact hall n u hn hc hv

end ClassicalFPP.ABPTV
