import ClassicalFPP.SectionFourPlaneDiscreteSeriesWeights
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finsupp.Order

/-! Positive diagonal form on the two weight strings of the plane module. -/

noncomputable section

open scoped BigOperators
set_option autoImplicit false

namespace ClassicalFPP.SectionFour.RealPlane

/-- The squared norm forced by adjointness of successive raising and
lowering operators, normalized to one at the lowest weight. -/
def planeDiscreteNormWeight (k n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, ((j + 1 : ℕ) : ℝ) * ((k + j : ℕ) : ℝ)

theorem planeDiscreteNormWeight_zero (k : ℕ) :
    planeDiscreteNormWeight k 0 = 1 := by
  simp [planeDiscreteNormWeight]

theorem planeDiscreteNormWeight_succ (k n : ℕ) :
    planeDiscreteNormWeight k (n + 1) =
      planeDiscreteNormWeight k n * ((n + 1 : ℕ) : ℝ) * ((k + n : ℕ) : ℝ) := by
  simp [planeDiscreteNormWeight, Finset.prod_range_succ, mul_assoc]

theorem planeDiscreteNormWeight_pos (k : ℕ) (hk : 0 < k) (n : ℕ) :
    0 < planeDiscreteNormWeight k n := by
  unfold planeDiscreteNormWeight
  apply Finset.prod_pos
  intro j _
  exact mul_pos (by exact_mod_cast Nat.succ_pos j)
    (by exact_mod_cast Nat.add_pos_left hk j)

/-- The positive diagonal quadratic form on the algebraic two-string
space. Its coefficients satisfy the adjointness recurrence. -/
def planeDiscreteEnergy (k : ℕ) (v : planeDiscreteCarrier) : ℝ :=
  v.sum (fun i z ↦ planeDiscreteNormWeight k i.2 * Complex.normSq z)

theorem planeDiscreteEnergy_nonneg (k : ℕ) (hk : 0 < k)
    (v : planeDiscreteCarrier) : 0 ≤ planeDiscreteEnergy k v := by
  change 0 ≤ ∑ i ∈ v.support,
    planeDiscreteNormWeight k i.2 * Complex.normSq (v i)
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (planeDiscreteNormWeight_pos k hk i.2).le
    (Complex.normSq_nonneg _)

theorem planeDiscreteEnergy_pos (k : ℕ) (hk : 0 < k)
    (v : planeDiscreteCarrier) (hv : v ≠ 0) :
    0 < planeDiscreteEnergy k v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push_neg at h
    apply hv
    ext i
    exact h i
  change 0 < ∑ j ∈ v.support,
    planeDiscreteNormWeight k j.2 * Complex.normSq (v j)
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (planeDiscreteNormWeight_pos k hk j.2).le
      (Complex.normSq_nonneg _)
  · exact ⟨i, Finsupp.mem_support_iff.mpr hi,
      mul_pos (planeDiscreteNormWeight_pos k hk i.2)
        (Complex.normSq_pos.mpr hi)⟩

theorem planeDiscreteEnergy_basis (k : ℕ) (s : Bool) (n : ℕ) :
    planeDiscreteEnergy k (planeDiscreteBasis s n) =
      planeDiscreteNormWeight k n := by
  simp [planeDiscreteEnergy, planeDiscreteBasis]

/-- The diagonal Hermitian pairing determined by the positive norms of
the two weight strings. -/
def planeDiscretePairing (k : ℕ)
    (v w : planeDiscreteCarrier) : ℂ :=
  v.sum (fun i z ↦ star z * (planeDiscreteNormWeight k i.2 : ℂ) * w i)

theorem planeDiscretePairing_basis (k : ℕ)
    (s t : Bool) (n l : ℕ) :
    planeDiscretePairing k (planeDiscreteBasis s n) (planeDiscreteBasis t l) =
      if (s, n) = (t, l) then (planeDiscreteNormWeight k n : ℂ) else 0 := by
  simp only [planeDiscretePairing, planeDiscreteBasis, Finsupp.sum_single_index,
    star_one, one_mul, Finsupp.single_apply]
  by_cases h : (s, n) = (t, l)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    simp
  · simp [h, eq_comm]

theorem planeDiscretePairing_self (k : ℕ) (v : planeDiscreteCarrier) :
    planeDiscretePairing k v v = (planeDiscreteEnergy k v : ℂ) := by
  simp only [planeDiscretePairing, planeDiscreteEnergy, Finsupp.sum]
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
  rw [Complex.star_def]
  ring

theorem planeDiscretePairing_self_pos (k : ℕ) (hk : 0 < k)
    (v : planeDiscreteCarrier) (hv : v ≠ 0) :
    0 < (planeDiscretePairing k v v).re := by
  rw [planeDiscretePairing_self]
  simpa using planeDiscreteEnergy_pos k hk v hv

theorem planeDiscretePairing_basis_smul_right (k : ℕ)
    (s t : Bool) (n l : ℕ) (c : ℂ) :
    planeDiscretePairing k (planeDiscreteBasis s n) (c • planeDiscreteBasis t l) =
      c * (if (s, n) = (t, l) then (planeDiscreteNormWeight k n : ℂ) else 0) := by
  by_cases hs : s = t <;> by_cases hn : n = l
  · subst t; subst l
    simp [planeDiscretePairing, planeDiscreteBasis, mul_comm]
  · simp [planeDiscretePairing, planeDiscreteBasis, hs, hn,
      Finsupp.single_apply]
  · simp [planeDiscretePairing, planeDiscreteBasis, hs, hn,
      Finsupp.single_apply]
  · simp [planeDiscretePairing, planeDiscreteBasis, hs, hn,
      Finsupp.single_apply]

theorem planeDiscretePairing_basis_smul_left (k : ℕ)
    (s t : Bool) (n l : ℕ) (c : ℂ) :
    planeDiscretePairing k (c • planeDiscreteBasis s n) (planeDiscreteBasis t l) =
      star c * (if (s, n) = (t, l) then (planeDiscreteNormWeight k n : ℂ) else 0) := by
  by_cases hs : s = t <;> by_cases hn : n = l
  · subst t; subst l
    by_cases hc : c = 0
    · subst c; simp [planeDiscretePairing, planeDiscreteBasis]
    · simp [planeDiscretePairing, planeDiscreteBasis, hc, mul_comm]
  · simp [planeDiscretePairing, planeDiscreteBasis, hs, hn,
      Finsupp.single_apply]
  · simp [planeDiscretePairing, planeDiscreteBasis, hs, hn,
      Finsupp.single_apply]
  · simp [planeDiscretePairing, planeDiscreteBasis, hs, hn,
      Finsupp.single_apply]

/-- The raising and lowering coefficients satisfy the required formal
adjoint relation on successive weights of the positive string. -/
theorem planeDiscrete_positive_ladder_adjoint_basis (k n : ℕ) :
    planeDiscretePairing k
      (planeDiscreteE k (planeDiscreteBasis true n))
      (planeDiscreteBasis true (n + 1)) =
    -planeDiscretePairing k (planeDiscreteBasis true n)
      (planeDiscreteF k (planeDiscreteBasis true (n + 1))) := by
  rw [planeDiscreteE_positive, planeDiscreteF_positive_succ,
    planeDiscretePairing_basis, planeDiscretePairing_basis_smul_right]
  simp only [ite_true]
  rw [planeDiscreteNormWeight_succ]
  push_cast
  ring

/-- The corresponding formal adjoint relation on successive weights of
the negative string. -/
theorem planeDiscrete_negative_ladder_adjoint_basis (k n : ℕ) :
    planeDiscretePairing k
      (planeDiscreteE k (planeDiscreteBasis false (n + 1)))
      (planeDiscreteBasis false n) =
    -planeDiscretePairing k (planeDiscreteBasis false (n + 1))
      (planeDiscreteF k (planeDiscreteBasis false n)) := by
  rw [planeDiscreteE_negative_succ, planeDiscreteF_negative,
    planeDiscretePairing_basis_smul_left, planeDiscretePairing_basis]
  simp only [ite_true]
  rw [planeDiscreteNormWeight_succ]
  simp only [star_neg, star_mul, map_add, map_natCast, Complex.star_def,
    Complex.conj_ofReal]
  simp only [map_one]
  push_cast
  ring

end ClassicalFPP.SectionFour.RealPlane
