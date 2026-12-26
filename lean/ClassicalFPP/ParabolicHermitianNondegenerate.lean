import ClassicalFPP.ParabolicDeterminantAdjoint
import Mathlib.RingTheory.SimpleModule.Basic

noncomputable section

namespace ClassicalFPP

/-- A nonzero invariant Hermitian form on a simple module is nondegenerate. -/
theorem nondegenerate_of_simple_enveloping_module {A E : Type*}
    [Ring A] [AddCommGroup E] [Module ℂ E] [Module A E] [IsSimpleModule A E]
    (H : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (hs : H.IsSymm) (hn : H ≠ 0)
    (adj : A → A) (hinv : ∀ (a : A) x y, H (a • x) y = H x (adj a • y)) :
    H.Nondegenerate := by
  let R : Submodule A E :=
    { carrier := {x | ∀ y, H x y = 0}
      zero_mem' := by simp
      add_mem' := fun {x z} hx hz y ↦ by simp only [map_add, LinearMap.add_apply, hx y, hz y, add_zero]
      smul_mem' := fun a _ hx y ↦ (hinv a _ y).trans (hx (adj a • y)) }
  have hr : R = ⊥ := by
    rcases eq_bot_or_eq_top R with he | he
    · exact he
    · exfalso
      apply hn
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      have hx : x ∈ R := he.symm ▸ Submodule.mem_top
      exact hx y
  have hl : H.SeparatingLeft := by
    intro x hx
    have hm : x ∈ R := hx
    rw [hr] at hm
    simpa using hm
  exact ⟨hl, fun x hx ↦ hl x fun y ↦ hs.eq_iff.mpr (hx y)⟩

end ClassicalFPP

open UniversalEnvelopingAlgebra LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a u v

variable {A₀ B : Type a} {g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V)
  (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)

local notation "d" => LieHom.comp (Q.leviDeterminantTwist σ) Q.oppositeLeviProjection
local notation "I" => compactLieInducedModule Q.oppositeParabolic d
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic d

/-- Nondegeneracy of the normalized opposite enveloping form follows from simplicity
of the induced enveloping module and nonvanishing of the Levi form. -/
theorem exists_nondegenerateNormalizedOppositeHermitian [IsSimpleModule U I]
    (hs : b.IsSymm) (hn : b ≠ 0)
    (h : ∀ (x : Q.l) v w, b (σ x v) w = b v (-σ (Q.leviConjugation x) w)) :
    ∃ H : I →ₗ⋆[ℂ] I →ₗ[ℂ] ℂ, H.IsSymm ∧ H.Nondegenerate ∧
      (∀ v w, H (j v) (j w) = b v w) ∧
      ∀ (u : U) x y, H (u • x) y = H x (complexEnvelopingAdjoint g₀ u • y) := by
  obtain ⟨H, hsym, hc, hinv⟩ := Q.exists_normalizedOppositeEnvelopingHermitian σ b hs h
  have hbase v w : H (j v) (j w) = b v w := by
    have he := hc v w 1
    simpa only [one_smul, envelopingProjection, ParabolicPBW.projection_one, map_one, Module.End.one_apply] using he
  have hne : H ≠ 0 := by
    intro hzero
    apply hn
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    simpa only [hzero, LinearMap.zero_apply] using (hbase v w).symm
  exact ⟨H, hsym, nondegenerate_of_simple_enveloping_module H hsym hne _ hinv, hbase, hinv⟩

end ClassicalFPP.ProperThetaStableParabolic
