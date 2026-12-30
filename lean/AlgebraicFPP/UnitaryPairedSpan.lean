import AlgebraicFPP.UnitaryPairedSymmetrization

/-! Spanning the compact Levi by definite matrix units and the complementary algebra. -/
noncomputable section
open Matrix
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 510000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace UnitaryDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ} (d : UnitaryBlockDatum p q) (o : Fin (p+q) ≃ d.SplitSlot)
  (k : Fin d.length)
local notation "r" => min (d.block k).topSize (d.block k).bottomSize
local notation "m" => (d.block k).topSize + (d.block k).bottomSize
local notation "I" => Fin (p+q)
local notation "G" => d.splitGram o
local notation "a₀" => paired d o k
local notation "M" => UnitaryMatrixLie p q

/-- Symmetrization preserves both the row block and the column
block supporting a matrix unit. -/
theorem symmetrize_support (x y i j : I)
    (h : ¬ ((o x).1 = (o i).1 ∧ (o y).1 = (o j).1)) :
    symmetrize d o (Matrix.single x y 1) i j = 0 := by
  let E : M := Matrix.single x y 1
  have h₁ : E i j = 0 := Matrix.single_apply_of_ne x y (1 : ℂ) i j fun ⟨e,e'⟩ ↦ h (by rw [e,e']; simp)
  have h₂ : E (d.mirror o i) (d.mirror o j) = 0 := by
    refine Matrix.single_apply_of_ne x y (1 : ℂ) _ _ ?_
    rintro ⟨e,e'⟩
    exact h (by rw [e,e',d.mirror_same_block,d.mirror_same_block]; simp)
  change (E + (G) * E * (G)) i j = 0
  rw [Matrix.add_apply,h₁,d.splitGram_sandwich,h₂,mul_zero,zero_mul,add_zero]

theorem symmetrize_fixed (X : M) :
    (G) * symmetrize d o X * (G) = symmetrize d o X := by
  change (G) * (X + (G) * X * (G)) * (G) = X + (G) * X * (G)
  rw [mul_add,add_mul,← mul_assoc (G) ((G) * X),← mul_assoc (G) (G),
    d.splitGram_square,one_mul,mul_assoc X,d.splitGram_square,mul_one]
  exact add_comm _ _

/-- The two copies of the compact matrix units together with the
unchanged complementary blocks span the compact subalgebra of the
Levi. -/
theorem compact_span (hb : (d.block k).topSize = (d.block k).bottomSize)
    {s : ℂ} (hs : s*s = 1) (W : Submodule ℂ (M))
    (h₁ : ∀ i j, (a₀).unit s s i j ∈ W) (h₂ : ∀ i j, (a₀).unit (-s) (-s) i j ∈ W)
    (h₃ : ∀ X : M, (∀ i j, (o i).1 ≠ (o j).1 → X i j = 0) → (G) * X * (G) = X →
      (∀ i j, (o i).1 = k ∨ (o j).1 = k → X i j = 0) → X ∈ W)
    (X : M) (hX : ∀ i j, (o i).1 ≠ (o j).1 → X i j = 0) (he : (G) * X * (G) = X) :
    X ∈ W := by
  have hu (i j : I) : symmetrize d o (Matrix.single i j (X i j)) ∈ W := by
    by_cases h : (o i).1 = (o j).1
    · have h' : symmetrize d o (Matrix.single i j 1) ∈ W := by
        by_cases hi : (o i).1 = k
        · exact symmetrize_balanced d o k hb hs W h₁ h₂ i j hi (h.symm.trans hi)
        refine h₃ _ ?_ (symmetrize_fixed d o _) ?_
        · intro u v huv
          apply symmetrize_support
          exact fun ⟨hu,hv⟩ ↦ huv (hu.symm.trans (h.trans hv))
        intro u v huv
        apply symmetrize_support
        rintro ⟨hu,hv⟩
        exact hi (huv.elim (hu.trans ·) (fun e ↦ h.trans (hv.trans e)))
      have e := W.smul_mem (X i j) h'
      rwa [← map_smul,Matrix.smul_single,smul_eq_mul,mul_one] at e
    rw [hX i j h,Matrix.single_zero,map_zero]
    exact W.zero_mem
  have hm : symmetrize d o X ∈ W := by
    rw [Matrix.matrix_eq_sum_single X,map_sum]
    exact W.sum_mem fun i _ ↦ by
      rw [map_sum]
      exact W.sum_mem fun j _ ↦ hu i j
  change X + (G) * X * (G) ∈ W at hm
  rw [he,← two_smul ℂ] at hm
  have h' := W.smul_mem (2 : ℂ)⁻¹ hm
  rwa [inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at h'

end UnitaryDeterminant

end ClassicalFPP
