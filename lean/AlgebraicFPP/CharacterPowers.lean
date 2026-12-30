import AlgebraicFPP.CompactCharacterStability
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingLeadingSymbol

/-! Elimination of compact factors from the leading term of an enveloping power. -/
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

private theorem power_filtration (X : g) (m : ℕ) : (i₀ X : U) ^ m ∈ F₊ m := by
  have h : (List.replicate m X).length ≤ m := by simp
  simpa only [List.map_replicate, List.prod_replicate] using prod_map_ι_mem_pbwFiltration ℂ g h

/-- Moving a compact factor to the right introduces commutators of
strictly lower degree. On the right, the character relation also
eliminates this factor. -/
theorem power_sub_mem_compact (X : g) (Y : k) (n : ℕ) :
    (i₀ (X+j Y)) ^ n - (i₀ X) ^ n ∈ (F₋ n) ⊔ (J₀) := by
  let M := (F₋ n) ⊔ (J₀)
  have hl : (F₋ n) ≤ M := le_sup_left
  have aux (b a : ℕ) (h : a + b = n) :
      (i₀ X) ^ a * (i₀ (X + j Y)) ^ b - (i₀ X) ^ n ∈ M := by
    induction b generalizing a with
    | zero => simp [Nat.add_zero] at h; simp [h]
    | succ b ih =>
      let w : U := (i₀ (X + j Y)) ^ b
      have hw : ⁅(i₀ (j Y) : U),w⁆ ∈ F₊ b :=
        lie_ι_mem_pbwFiltrationPrevious (b + 1) (j Y) (power_filtration (X + j Y) b)
      have hm {v : U} (hv : v ∈ F₊ b) : (i₀ X) ^ a * v ∈ F₋ n := by
        rw [← h, Nat.add_succ, pbwFiltrationPrevious_succ]
        exact mul_mem_pbwFiltration ℂ g (power_filtration X a) hv
      have hr : (i₀ X) ^ a * w * i₀ (j Y) ∈ M := by
        have hu := hm (power_filtration (X + j Y) b)
        have hc : (i₀ X) ^ a * w * i₀ (j Y) - ζ Y • ((i₀ X) ^ a * w) ∈ M :=
          (show (J₀) ≤ M from le_sup_right) (compact_character_relation j ζ Y _)
        exact (M.sub_mem_iff_left (M.smul_mem (ζ Y) (hl hu))).mp hc
      have hc := hl (hm hw)
      rw [LieRing.of_associative_ring_bracket, mul_sub, ← mul_assoc _ w] at hc
      have ht := (M.sub_mem_iff_left hr).mp hc
      rw [pow_succ']
      change (i₀ X) ^ a * (i₀ (X + j Y) * w) - _ ∈ M
      rw [map_add,add_mul,mul_add,← mul_assoc,← pow_succ,add_sub_right_comm]
      exact M.add_mem (ih (a+1) (by omega)) ht
  simpa only [pow_zero,one_mul] using aux n 0 (Nat.zero_add n)

end ClassicalFPP.ABPTV
