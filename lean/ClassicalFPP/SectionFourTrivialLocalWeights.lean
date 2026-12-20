import ClassicalFPP.SectionFourLemma47BlockHighestWeights
import ClassicalFPP.SectionFourTrivialLocal

/-! Comparison of weights before and after splitting a compact block. -/

noncomputable section

open Matrix LieAlgebra LieModule

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] lemma47_matrixDiagonal_nilpotent

variable {n : ℕ} {J V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "I" => Fin (n + 1)
local notation "M" => Matrix I I ℂ
local notation "H" => matrixDiagonalLie (n + 1)
local notation "χ" β => (matrixRowWeight (n + 1) (fun i ↦ ((β i : ℤ) : ℂ)) : H → ℂ)
local notation "W" β => (weightSpace V (χ β)).toSubmodule
variable [LieRingModule (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) V]
  [LieModule ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) V]

variable (block : Fin (n + 1) → J) (ord : Fin (n + 1) → ℕ)
local notation "L" => matrixBlockLie block
private local instance : LieRingModule L V := LieRingModule.compLieHom V (matrixBlockLie block).incl
private local instance : LieModule ℂ L V := LieModule.compLieHom V (matrixBlockLie block).incl

/-- Every integral linear functional nonincreasing along the lower
roots is maximized at a highest weight of the block constituent. -/
theorem matrixBlock_weight_sum_le (hord : ∀ i j, block i = block j → ord i = ord j → i = j)
    (U : LieSubmodule ℂ L V) (hU : IsAtom U)
    (μ : I → ℤ) (u : V) (hu : u ∈ U) (hu0 : u ≠ 0) (hμ : u ∈ W μ)
    (hupper : ∀ i j, block i = block j → ord i < ord j → ⁅Matrix.single i j (1 : ℂ), u⁆ = 0)
    (β : I → ℤ) (z : V) (hz : z ∈ U) (hz0 : z ≠ 0) (hzβ : z ∈ W β) (c : I → ℤ)
    (hc : ∀ i j, block i = block j → ord j < ord i → c i ≤ c j) :
    (∑ i, c i * β i) ≤ ∑ i, c i * μ i := by
  classical
  let S : Set (I → ℤ) := {κ | (∑ l, c l * κ l) ≤ ∑ l, c l * μ l}
  have hm : μ ∈ S := show (∑ l, c l * μ l) ≤ ∑ l, c l * μ l from le_rfl
  refine matrixBlock_weight_mem_of_closed block ord hord U hU μ u hu hu0 hμ hupper S hm ?_ β z hz hz0 hzβ
  intro κ hκ i j hb hlt
  have h := hc i j hb hlt
  change (∑ l, c l * κ l) ≤ ∑ l, c l * μ l at hκ
  have hsum (l : I) :
      c l * (κ l + ((if l = i then 1 else 0) - (if l = j then 1 else 0))) =
        c l * κ l + ((if l = i then c l else 0) - (if l = j then c l else 0)) := by
    rw [mul_add, mul_sub]
    by_cases hi : l = i <;> by_cases hj : l = j <;> simp [hi, hj]
  change (∑ l, c l * (κ l + ((if l = i then 1 else 0) - (if l = j then 1 else 0)))) ≤ ∑ l, c l * μ l
  simp only [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  exact add_le_of_le_of_nonpos hκ (sub_nonpos.mpr h)

/-- The block trace is unchanged on passing to a weight in a finer
restriction, since it is constant under the roots within the block. -/
theorem matrixBlock_weight_trace_eq (hord : ∀ i j, block i = block j → ord i = ord j → i = j)
    (U : LieSubmodule ℂ L V) (hU : IsAtom U)
    (μ : I → ℤ) (u : V) (hu : u ∈ U) (hu0 : u ≠ 0) (hμ : u ∈ W μ)
    (hupper : ∀ i j, block i = block j → ord i < ord j → ⁅Matrix.single i j (1 : ℂ), u⁆ = 0)
    (β : I → ℤ) (z : V) (hz : z ∈ U) (hz0 : z ≠ 0) (hzβ : z ∈ W β) (a : J) [DecidableEq J] :
    (∑ i, if block i = a then β i else 0) = ∑ i, if block i = a then μ i else 0 := by
  let c (i : I) : ℤ := if block i = a then 1 else 0
  have hc (i j : I) (hb : block i = block j) : c i = c j := by simp [c, hb]
  have hp := matrixBlock_weight_sum_le block ord hord U hU μ u hu hu0 hμ hupper β z hz hz0 hzβ
    c (fun i j hb _ ↦ (hc i j hb).le)
  have hm := matrixBlock_weight_sum_le block ord hord U hU μ u hu hu0 hμ hupper β z hz hz0 hzβ
    (-c) (fun i j hb _ ↦ by change -c i ≤ -c j; rw [hc i j hb])
  have h₁ (κ : I → ℤ) : (∑ i, c i * κ i) = ∑ i, if block i = a then κ i else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : block i = a <;> simp [c, hi]
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at hm
  exact (h₁ β).symm.trans ((le_antisymm hp (neg_le_neg_iff.mp hm)).trans (h₁ μ))

/-- On the first coordinate of an unchanged block, the highest
coordinate of the coarser constituent bounds every finer weight. -/
theorem matrixBlock_weight_first_le (hord : ∀ i j, block i = block j → ord i = ord j → i = j)
    (U : LieSubmodule ℂ L V) (hU : IsAtom U)
    (μ : I → ℤ) (u : V) (hu : u ∈ U) (hu0 : u ≠ 0) (hμ : u ∈ W μ)
    (hupper : ∀ i j, block i = block j → ord i < ord j → ⁅Matrix.single i j (1 : ℂ), u⁆ = 0)
    (β : I → ℤ) (z : V) (hz : z ∈ U) (hz0 : z ≠ 0) (hzβ : z ∈ W β) (a : I)
    (ha : ∀ i, block i = block a → ord a ≤ ord i) : β a ≤ μ a := by
  let c (i : I) : ℤ := if i = a then 1 else 0
  have hc (i j : I) (hb : block i = block j) (hlt : ord j < ord i) : c i ≤ c j := by
    by_cases hi : i = a
    · subst i
      exact (not_lt_of_ge (ha j hb.symm) hlt).elim
    · simp only [c, if_neg hi]
      split <;> norm_num
  have h := matrixBlock_weight_sum_le block ord hord U hU μ u hu hu0 hμ hupper β z hz hz0 hzβ c hc
  simpa only [c, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] using h

/-- The local highest weight has the stated trace and the sharper
coordinate bounds when the unique raise of Lemma 4.7 belongs to
another block. For each retained block, the ordering is required to
keep its original first coordinate. -/
theorem matrixBlock_local_bounds_of_single_raise {R j b m : ℕ} {A : ℤ} {k : Fin R → ℕ}
    (w : EnlargedCompactWeight R j b m) (hw : w.RaisedOnce A k)
    (e : EnlargedCompactWeight.Coordinates R j b m ≃ I) [DecidableEq J] (a : J)
    (hplanes : ∀ p : Fin R, block (e (.inl (.inl p))) = block (e (.inl (.inr p))))
    (hfirst : ∀ x : EnlargedCompactWeight.Coordinates R j b m,
      ((∃ p : Fin R, x = .inl (.inl p)) ∨ (∃ p : Fin b, x = .inr (.inl (.inr p)))) →
      block (e x) ≠ a → ∀ i, block i = block (e x) → ord (e x) ≤ ord i)
    (hord : ∀ i j, block i = block j → ord i = ord j → i = j)
    (U : LieSubmodule ℂ L V) (hU : IsAtom U)
    (μ : I → ℤ) (u : V) (hu : u ∈ U) (hu0 : u ≠ 0) (hμ : u ∈ W μ)
    (hupper : ∀ i j, block i = block j → ord i < ord j → ⁅Matrix.single i j (1 : ℂ), u⁆ = 0)
    (z : V) (hz : z ∈ U) (hz0 : z ≠ 0) (hzβ : z ∈ W (fun i ↦ w.row (e.symm i)))
    (hcap : ∀ i, μ i ≤ A + 1) (hpair : ∀ i j, i ≠ j → μ i + μ j ≤ 2 * A + 1) :
    ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧
      (∑ i, if block i = a then μ i else 0) =
        (∑ i, if block i = a then (EnlargedCompactWeight.original A k).row (e.symm i) else 0) + 2 * ε ∧
      (∀ i, block i = a → μ i ≤ A + ε) ∧
      ∀ i j, i ≠ j → block i = a → block j = a → μ i + μ j ≤ 2 * A + ε := by
  classical
  let S := Finset.univ.filter (fun i : EnlargedCompactWeight.Coordinates R j b m ↦ block (e i) = a)
  have hS (p : Fin R) : Sum.inl (Sum.inl p) ∈ S ↔ Sum.inl (Sum.inr p) ∈ S := by simp [S, hplanes]
  obtain ⟨x, hx, hxfirst, htrace⟩ := hw.exists_raise_and_block_trace
  have ht := htrace S hS
  have hsum (r : EnlargedCompactWeight.Coordinates R j b m → ℤ) :
      (∑ i, if block i = a then r (e.symm i) else 0) = ∑ i ∈ S, r i := by
    unfold S
    rw [← e.sum_comp (fun i ↦ if block i = a then r (e.symm i) else 0), Finset.sum_filter]
    simp only [Equiv.symm_apply_apply]
  have hcoarse := matrixBlock_weight_trace_eq block ord hord U hU μ u hu hu0 hμ hupper
    (fun i ↦ w.row (e.symm i)) z hz hz0 hzβ a
  rw [hsum] at hcoarse
  rw [hcoarse, ← hsum] at ht
  change (∑ i, if block i = a then μ i else 0) = _ at ht
  by_cases he : block (e x) = a
  · refine ⟨1, Or.inr rfl, ?_, fun i _ ↦ hcap i, fun i j hij _ _ ↦ hpair i j hij⟩
    simpa [S, he] using ht
  · have hμx : w.row x ≤ μ (e x) := by
      simpa only [Equiv.symm_apply_apply] using
        (matrixBlock_weight_first_le block ord hord U hU μ u hu hu0 hμ hupper
          (fun i ↦ w.row (e.symm i)) z hz hz0 hzβ (e x) (hfirst x hxfirst he))
    have hbound (i : I) (hi : block i = a) : μ i ≤ A := by
      have hne : i ≠ e x := fun hi' ↦ he (hi' ▸ hi)
      have hp := hpair i (e x) hne
      omega
    refine ⟨0, Or.inl rfl, ?_, fun i hi ↦ by simpa using hbound i hi, ?_⟩
    · simpa [S, he] using ht
    · intro i j _ hi hj
      have h := add_le_add (hbound i hi) (hbound j hj)
      omega
end ClassicalFPP.SectionFour
