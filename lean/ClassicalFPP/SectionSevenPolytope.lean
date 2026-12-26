import ClassicalFPP.SectionSevenPrefix

/-! Equation (7.2) of the concluding proof. A weight of the even row
is written in doubled coordinates. A paired spin weight is ±1 in the
same convention, and a diagonal weight is integral. -/

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ClassicalFPP.SectionSeven
variable {r : ℕ}

def highestRow (l : Fin r → ℕ) (J : Finset (Fin r)) (i : Fin r) : ℤ :=
  2 * (l i : ℤ) - 1 + if i ∈ J then 2 else 0

def allowance (J : Finset (Fin r)) (k : ℕ) : ℤ :=
  ∑ i ∈ initialAxes r k, if i ∈ J then (1 : ℤ) else 0

@[simp] theorem allowance_empty (k : ℕ) : allowance (∅ : Finset (Fin r)) k = 0 := by
  simp [allowance]

@[simp] theorem allowance_singleton (j : Fin r) (k : ℕ) :
    allowance {j} k = if j.val < k then 1 else 0 := by
  simp [allowance]

def Polytope (l : Fin r → ℕ) (J : Finset (Fin r)) (b : Fin r → ℤ) : Prop :=
  ∀ A : Finset (Fin r), ∑ i ∈ A, |b i| ≤
    (∑ i ∈ initialAxes r A.card, (l i : ℤ)) + allowance J A.card

/-- An even-row weight and an odd spin weight in the restriction
to the simultaneous rotations. -/
structure PairedWeight (l : Fin r → ℕ) (J : Finset (Fin r)) (b : Fin r → ℤ) where
  W : (Fin r → ℤ) → Prop
  diagram : Diagram (highestRow l J) W
  even : Fin r → ℤ
  odd : Fin r → ℤ
  occurs : W even
  spin : ∀ i, |odd i| = 1
  paired : ∀ i, 2 * b i = even i + odd i

variable {l : Fin r → ℕ} {b : Fin r → ℤ} {J : Finset (Fin r)}

theorem highest_pos (hl : ∀ i, 2 ≤ l i) (J : Finset (Fin r)) (i : Fin r) :
    0 < highestRow l J i := by
  have := hl i
  unfold highestRow
  split <;> omega

theorem sum_highest (l : Fin r → ℕ) (J : Finset (Fin r)) (k : ℕ) (hk : k ≤ r) :
    ∑ i ∈ initialAxes r k, highestRow l J i =
      2 * ((∑ i ∈ initialAxes r k, (l i : ℤ)) + allowance J k) - k := by
  have eq (i : Fin r) : highestRow l J i =
      2 * ((l i : ℤ) + if i ∈ J then 1 else 0) - 1 := by
    unfold highestRow
    split <;> omega
  simp only [eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, initialAxes_card hk, nsmul_eq_mul, mul_one, allowance]

namespace PairedWeight
variable (B : PairedWeight l J b) (hl : ∀ i, 2 ≤ l i)

theorem even_lower (i : Fin r) : 2 * |b i| - 1 ≤ |B.even i| := by
  have h := abs_add_le (B.even i) (B.odd i)
  rw [← B.paired, B.spin] at h
  simp only [abs_eq_max_neg] at h ⊢
  omega

include B hl in
theorem polytope : Polytope l J b := by
  intro A
  have bound := B.diagram.subset B.occurs (fun i ↦ (highest_pos hl J i).le) A
  have le := (Finset.sum_le_sum (s := A) (fun i _ ↦ B.even_lower i)).trans bound
  have size : A.card ≤ r := (Finset.card_le_univ A).trans_eq (Fintype.card_fin r)
  rw [sum_highest _ _ _ size, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, mul_one] at le
  omega

variable (U : PairedWeight l ∅ b)
include hl in
/-- The initial fibre is forced, and its orientation has even parity.
The equality holds separately in every plane, with no averaging over
equal degrees. -/
theorem saturated (hf : ∀ i, (l i : ℤ) ≤ |b i|) :
    (∀ i, |b i| = l i ∧ b i = U.odd i * l i ∧
      U.even i = U.odd i * (2 * (l i : ℤ) - 1)) ∧ ∏ i, U.odd i = 1 := by
  have h₁ := U.polytope hl Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin, initialAxes_self, allowance_empty, add_zero] at h₁
  have le (i) (_ : i ∈ Finset.univ) := hf i
  have eq (i) : |b i| = l i :=
    ((Finset.sum_eq_sum_iff_of_le le).mp ((Finset.sum_le_sum le).antisymm h₁)
      i (Finset.mem_univ _)).symm
  have h₂ := U.diagram.subset U.occurs (fun i ↦ (highest_pos hl ∅ i).le) Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin, initialAxes_self] at h₂
  have low (i) (_ : i ∈ Finset.univ) : highestRow l ∅ i ≤ |U.even i| := by
    simpa [highestRow, eq i] using U.even_lower i
  have he := (Finset.sum_le_sum low).antisymm h₂
  have point (i) : orientation U.even i = U.odd i ∧ b i = U.odd i * l i ∧
      U.even i = U.odd i * (2 * (l i : ℤ) - 1) := by
    have h₃ := (Finset.sum_eq_sum_iff_of_le low).mp he i (Finset.mem_univ _)
    have h₄ := U.spin i
    have h₅ := U.paired i
    have h₆ := eq i
    have := hl i
    simp [highestRow, abs_eq_max_neg] at h₃ h₄ h₆
    unfold orientation
    rcases (show U.odd i = 1 ∨ U.odd i = -1 by omega) with h | h <;>
      rw [h] <;> simp only [one_mul, neg_one_mul] <;> split_ifs <;> omega
  refine ⟨fun i ↦ ⟨eq i, (point i).2⟩, ?_⟩
  rw [← show orientation U.even = U.odd from funext (fun i ↦ (point i).1)]
  exact U.diagram.even_of_saturated U.occurs (highest_pos hl ∅) he.le

end PairedWeight
end ClassicalFPP.SectionSeven
