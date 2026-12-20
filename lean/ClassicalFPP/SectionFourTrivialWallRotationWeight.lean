import ClassicalFPP.SectionFourTrivialLocalWeights

/-! Bounds for the diagonal weight of the compact rotation generator. -/

noncomputable section
open Matrix LieAlgebra LieModule

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] lemma47_matrixDiagonal_nilpotent

variable {n : ℕ} {J V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "I" => Fin (n + 1)
local notation "H" => matrixDiagonalLie (n + 1)
local notation "χ" β => (matrixRowWeight (n + 1) (fun i ↦ ((β i : ℤ) : ℂ)) : H → ℂ)
local notation "W" β => (weightSpace V (χ β)).toSubmodule
variable [LieRingModule (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) V]
  [LieModule ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) V]

variable (block : Fin (n + 1) → J) (ord : Fin (n + 1) → ℕ)
local notation "L" => matrixBlockLie block
private local instance : LieRingModule L V := LieRingModule.compLieHom V (matrixBlockLie block).incl
private local instance : LieModule ℂ L V := LieModule.compLieHom V (matrixBlockLie block).incl

/-- On an irreducible compact block constituent the diagonal functional
with coefficient one at the first axis and minus one at the last axis
is bounded above by its value on the highest weight. -/
theorem matrixBlock_weight_first_sub_last_le
    (hord : ∀ i j, block i = block j → ord i = ord j → i = j)
    (U : LieSubmodule ℂ L V) (hU : IsAtom U)
    (μ : I → ℤ) (u : V) (hu : u ∈ U) (hu0 : u ≠ 0) (hμ : u ∈ W μ)
    (hupper : ∀ i j, block i = block j → ord i < ord j → ⁅Matrix.single i j (1 : ℂ), u⁆ = 0)
    (β : I → ℤ) (z : V) (hz : z ∈ U) (hz0 : z ≠ 0) (hzβ : z ∈ W β)
    (a b : I)
    (ha : ∀ i, block i = block a → ord a ≤ ord i)
    (hb : ∀ i, block i = block b → ord i ≤ ord b) :
    β a - β b ≤ μ a - μ b := by
  let c (i : I) : ℤ := (if i = a then 1 else 0) - (if i = b then 1 else 0)
  have hc (i j : I) (hij : block i = block j) (hordij : ord j < ord i) : c i ≤ c j := by
    have hia : i ≠ a := by
      rintro rfl
      exact (not_lt_of_ge (ha j hij.symm)) hordij
    have hjb : j ≠ b := by
      rintro rfl
      exact (not_lt_of_ge (hb i hij)) hordij
    simp only [c, if_neg hia, if_neg hjb, zero_sub, sub_zero]
    split <;> split <;> norm_num
  have h := matrixBlock_weight_sum_le block ord hord U hU μ u hu hu0 hμ hupper β z hz hz0 hzβ c hc
  simpa only [c, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] using h

/-- Sums over initial intervals of an ordered block are bounded by the
corresponding sums of the highest weight. -/
theorem matrixBlock_weight_cut_le [DecidableEq J]
    (hord : ∀ i j, block i = block j → ord i = ord j → i = j)
    (U : LieSubmodule ℂ L V) (hU : IsAtom U)
    (μ : I → ℤ) (u : V) (hu : u ∈ U) (hu0 : u ≠ 0) (hμ : u ∈ W μ)
    (hupper : ∀ i j, block i = block j → ord i < ord j → ⁅Matrix.single i j (1 : ℂ), u⁆ = 0)
    (β : I → ℤ) (z : V) (hz : z ∈ U) (hz0 : z ≠ 0) (hzβ : z ∈ W β)
    (a : J) (t : ℕ) :
    (∑ i, if block i = a ∧ ord i ≤ t then β i else 0) ≤
      ∑ i, if block i = a ∧ ord i ≤ t then μ i else 0 := by
  let c (i : I) : ℤ := if block i = a ∧ ord i ≤ t then 1 else 0
  have hc (i j : I) (hij : block i = block j) (hordij : ord j < ord i) : c i ≤ c j := by
    by_cases h : block i = a ∧ ord i ≤ t
    · simp [c, h, hij.symm.trans h.1, hordij.le.trans h.2]
    · simp only [c, if_neg h]
      split <;> norm_num
  simpa only [c, ite_mul, one_mul, zero_mul] using
    matrixBlock_weight_sum_le block ord hord U hU μ u hu hu0 hμ hupper β z hz hz0 hzβ c hc

end ClassicalFPP.SectionFour
