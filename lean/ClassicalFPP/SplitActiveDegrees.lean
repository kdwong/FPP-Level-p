import ClassicalFPP.SectionFourTrivialPrescribedTwoLineCoordinates

/-! Lowest active compact types of the three relative groups.
For the end group the indices start at zero, so twice the
half-sum of the positive compact roots has entries m - 2i. -/

noncomputable section
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

/-- A circle weight has the parity prescribed by the two
determinant characters and has least absolute value in that class. -/
def LeastLineDegree (a b : ℕ) (j : ℤ) : Prop :=
  j % 2 = ((a : ℤ) + b) % 2 ∧ ∀ t : ℤ, t % 2 = ((a : ℤ) + b) % 2 → |j| ≤ |t|

/-- The parities of the line factors in the full tensor. -/
def splitLineExponent {j b : ℕ} (a : ℕ) : Fin j ⊕ Fin b → ℕ :=
  Sum.elim (fun _ ↦ a) (fun _ ↦ a - 1)

theorem leastLineDegree_of_parity {a b : ℕ} {j : ℤ}
    (h : j = 0 ∨ j = 1) (hp : j % 2 = ((a : ℤ) + b) % 2) :
    LeastLineDegree a b j := by
  refine ⟨hp, fun t ht ↦ ?_⟩
  have hh : 0 ≤ j := by omega
  rw [abs_of_nonneg hh]
  rcases le_total (0 : ℤ) t with h' | h'
  · rw [abs_of_nonneg h']
    omega
  · rw [abs_of_nonpos h']
    omega

theorem leastLineDegree_moving {j b : ℕ} (m : ℕ) (p : Fin b) (q : Fin j ⊕ Fin b) :
    LeastLineDegree (splitLineExponent (j := j) (m + 1) (.inr p))
      (splitLineExponent (m + 1) q) (prescribedTwoLineParity q) := by
  apply leastLineDegree_of_parity (prescribedTwoLineParity_zero_or_one q)
  cases q <;> simp only [prescribedTwoLineParity, splitLineExponent, Sum.elim_inl, Sum.elim_inr] <;> omega

/-- In the compact Lie algebra of the three-dimensional block,
the irreducible of highest weight 2j has circle weights -j through j.
A plane of degree k has absolute weights k + 2s. -/
def LeastThreeDegree (k j : ℕ) : Prop :=
  (∃ s : ℕ, k + 2*s ≤ j) ∧
    ∀ l s : ℕ, k + 2*s ≤ l → (2*j + 2)^2 ≤ (2*l + 2)^2

theorem leastThreeDegree (k : ℕ) : LeastThreeDegree k k :=
  ⟨⟨0, by simp⟩, fun l s h ↦ Nat.pow_le_pow_left (by omega) _⟩

/-- The shifted squared norm for U(m+1). -/
def endCompactNorm (m : ℕ) (μ : Fin (m + 1) → ℤ) : ℤ :=
  ∑ i, (μ i + m - 2*(i.val : ℤ))^2

/-- Highest weight of the determinant twist of the dual defining type. -/
def endDualRow (m a : ℕ) (i : Fin (m + 1)) : ℤ :=
  (a : ℤ) - if i = Fin.last m then 1 else 0

/-- The last coordinate has the required parity. Interlacing
with a compact type of the scalar holomorphic discrete series
bounds the first m coordinates below by a. The norm comparison
is imposed for every row satisfying this necessary condition. -/
def LeastEndExtension (m a b : ℕ) : Prop :=
  endDualRow m a (Fin.last m) % 2 = (b : ℤ) % 2 ∧
  ∀ μ : Fin (m + 1) → ℤ, (∀ i : Fin m, (a : ℤ) ≤ μ i.castSucc) →
    endCompactNorm m (endDualRow m a) ≤ endCompactNorm m μ

/-- For a = m+1 the final shifted entry vanishes. Every other
shifted entry is positive and attains its individual lower bound. -/
theorem leastEndExtension (m : ℕ) : LeastEndExtension m (m + 1) m := by
  refine ⟨by simp [endDualRow], fun μ hμ ↦ ?_⟩
  apply Finset.sum_le_sum
  intro i _
  induction i using Fin.lastCases with
  | last =>
    simp only [endDualRow, if_true, Fin.val_last, Nat.cast_add, Nat.cast_one]
    have he : (m : ℤ) + 1 - 1 + m - 2*m = 0 := by ring
    rw [he, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  | cast i =>
    simp only [endDualRow, Fin.castSucc_ne_last, if_false, sub_zero, Fin.val_castSucc]
    have h := hμ i
    have hi := i.isLt
    exact pow_le_pow_left₀ (by omega) (by omega) _

end ClassicalFPP.SectionFour
