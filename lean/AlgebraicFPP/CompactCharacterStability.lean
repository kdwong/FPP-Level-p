import AlgebraicFPP.CompactCharacterIdeal

/-! Right multiplication by a compact element and stability of the character ideal. -/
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
local notation "I₀" => compactCharacterIdeal j ζ

theorem compact_generator_mem (X : k) :
    i₀ (j X) - algebraMap ℂ (U) (ζ X) ∈ I₀ :=
  Submodule.subset_span ⟨X,rfl⟩

theorem compact_character_relation (X : k) (a : U) :
    a * i₀ (j X) - ζ X • a ∈ I₀ := by
  have h := (I₀).smul_mem a (compact_generator_mem j ζ X)
  rw [smul_eq_mul,mul_sub,← Algebra.commutes (ζ X) a,← Algebra.smul_def] at h
  exact h

theorem compactCharacterIdeal_stable (X : k) (a : U) (ha : a ∈ I₀) :
    ⁅(i₀ (j X) : U),a⁆ ∈ I₀ := by
  have h₁ : a * i₀ (j X) ∈ I₀ := by
    have h := (I₀).add_mem (compact_character_relation j ζ X a)
      (show ζ X • a ∈ I₀ from ((I₀).restrictScalars ℂ).smul_mem _ ha)
    rwa [sub_add_cancel] at h
  exact (I₀).sub_mem ((I₀).smul_mem _ ha) h₁

end ClassicalFPP.ABPTV
