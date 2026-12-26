import ClassicalFPP.SectionFiveLowestWeight
import ClassicalFPP.SectionFiveSites
import ClassicalFPP.SectionFiveQuaternionicCompactNorm

/-! The full shifted compact norm in Proposition 5.2, including every tail term. -/

noncomputable section
open scoped Classical BigOperators TensorProduct
open LieAlgebra Langlands.RealCoveringGroups

namespace ClassicalFPP.SectionFive

/-- The excess of the squared shifted norm of a compact row over the
squared shifted norm of the zero row. -/
def compactRowExcess {n : ℕ} (α : Weight n) : ℤ :=
  ∑ i, ((α i : ℤ) ^ 2 + 4 * ((n : ℤ) - i.val) * α i)

theorem compactRowExcess_nonneg {n : ℕ} (α : Weight n) : 0 ≤ compactRowExcess α := by
  apply Finset.sum_nonneg
  intro i _
  have hi : 0 ≤ (n : ℤ) - i.val := by have := i.isLt; omega
  exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hi) (by positivity))

/-- The diagonal prefix inequalities imply the full norm-excess inequality;
the last `m` coordinates of the first row are included. -/
theorem residual_full_norm_excess_minimum {s m : ℕ}
    (ξ : Weight (s + m)) (η lam : Weight s) (hlam : Antitone lam)
    (hbound : ∀ i, lam i ≤ 2 * m + 1)
    (hprefix : ∀ j, j ≤ s → prefixSum (fun i ↦ (lam i : ℤ)) j ≤
      prefixSum (fun i ↦ (ξ (i.castAdd m) : ℤ) + η i) j) :
    compactRowExcess lam ≤ compactRowExcess ξ + compactRowExcess η := by
  let F := fun i : Fin (s + m) ↦
    (ξ i : ℤ) ^ 2 + 4 * ((s + m : ℕ) - (i.val : ℤ)) * ξ i
  have h := residual_norm_minimum (fun i ↦ ξ (i.castAdd m)) η lam hlam hbound hprefix
  have hh : compactRowExcess lam ≤
      (∑ i : Fin s, F (i.castAdd m)) + compactRowExcess η := by
    apply h.trans_eq
    unfold compactRowExcess
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [F]
    ring
  have ht : 0 ≤ ∑ i : Fin m, F (i.natAdd s) := by
    apply Finset.sum_nonneg
    intro i _
    have hi : 0 ≤ ((s + m : ℕ) : ℤ) - (i.natAdd s).val := by
      have := (i.natAdd s).isLt
      omega
    exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hi) (by positivity))
  have he : compactRowExcess ξ = (∑ i : Fin s, F (i.castAdd m)) +
      ∑ i : Fin m, F (i.natAdd s) := Fin.sum_univ_add F
  omega

private theorem shifted_row_square_sum {n : ℕ} (α : Weight n) :
    ((rowSites α).map (fun t : ℕ ↦ (t : ℝ) ^ 2)).sum =
      (compactRowExcess α : ℝ) +
        ((rowSites (0 : Weight n)).map (fun t : ℕ ↦ (t : ℝ) ^ 2)).sum := by
  simp only [rowSites, Multiset.map_map, compactRowExcess, Int.cast_sum,
    Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_natCast]
  change (∑ i : Fin n, (site α i : ℝ) ^ 2) =
    (∑ i : Fin n, ((α i : ℝ) ^ 2 + 4 * ((n : ℝ) - i.val) * α i)) +
      ∑ i : Fin n, (site (0 : Weight n) i : ℝ) ^ 2
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [site, Pi.zero_apply, zero_add, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_sub (Nat.le_of_lt i.isLt)]
  ring

private local instance (p q : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (SectionSix.signaturePlaneSign (Fin p) (Fin q))) :=
  quaternionicSymplecticRealLie_isKilling _ (SectionSix.signaturePlaneSign_square (Fin p) (Fin q))

private local instance (p q : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (SectionSix.signaturePlaneSign (Fin p) (Fin q))) :=
  isKilling_complexification

/-- The established coordinate norm formula identifies the full original
compact norm with the sum of the two row excesses and its value at zero. -/
theorem originalQuaternionicRowWeight_cost_excess {p q : ℕ} (α : Weight p) (β : Weight q) :
    (originalQuaternionicCompactWeightData p q).cost (originalQuaternionicRowWeight p q α β) =
      ((compactRowExcess α + compactRowExcess β : ℤ) : ℝ) +
        (originalQuaternionicCompactWeightData p q).cost
          (originalQuaternionicRowWeight p q (0 : Weight p) (0 : Weight q)) := by
  rw [originalQuaternionicRowWeight_cost_sites, originalQuaternionicRowWeight_cost_sites]
  simp only [sites, Multiset.map_add, Multiset.sum_add]
  rw [shifted_row_square_sum α, shifted_row_square_sum β, Int.cast_add]
  ring

/-- The full original compact norm is minimized by `(0|lam)` whenever
the occurring rows satisfy the diagonal prefix inequalities. -/
theorem originalQuaternionic_residual_cost_minimum {s m : ℕ}
    (ξ : Weight (s + m)) (η lam : Weight s) (hlam : Antitone lam)
    (hbound : ∀ i, lam i ≤ 2 * m + 1)
    (hprefix : ∀ j, j ≤ s → prefixSum (fun i ↦ (lam i : ℤ)) j ≤
      prefixSum (fun i ↦ (ξ (i.castAdd m) : ℤ) + η i) j) :
    (originalQuaternionicCompactWeightData (s + m) s).cost
        (originalQuaternionicRowWeight (s + m) s (0 : Weight (s + m)) lam) ≤
      (originalQuaternionicCompactWeightData (s + m) s).cost
        (originalQuaternionicRowWeight (s + m) s ξ η) := by
  rw [originalQuaternionicRowWeight_cost_excess (0 : Weight (s + m)) lam,
    originalQuaternionicRowWeight_cost_excess ξ η]
  have hz : compactRowExcess (0 : Weight (s + m)) = 0 := by simp [compactRowExcess]
  rw [hz, zero_add]
  have h : (compactRowExcess lam : ℝ) ≤ ((compactRowExcess ξ + compactRowExcess η : ℤ) : ℝ) := by
    exact_mod_cast residual_full_norm_excess_minimum ξ η lam hlam hbound hprefix
  linarith

/-- The same norm inequality in ranks `a≥s`, without a choice of an
identification of `a` with a sum. -/
theorem originalQuaternionic_residual_cost_minimum_of_le {a s : ℕ} (hsa : s ≤ a)
    (ξ : Weight a) (η lam : Weight s) (hlam : Antitone lam)
    (hbound : ∀ i, lam i ≤ 2 * (a - s) + 1)
    (hprefix : ∀ j, j ≤ s → prefixSum (fun i ↦ (lam i : ℤ)) j ≤
      prefixSum (fun i ↦ (ξ (Fin.castLE hsa i) : ℤ) + η i) j) :
    (originalQuaternionicCompactWeightData a s).cost
        (originalQuaternionicRowWeight a s (0 : Weight a) lam) ≤
      (originalQuaternionicCompactWeightData a s).cost
        (originalQuaternionicRowWeight a s ξ η) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hsa
  simp only [Nat.add_sub_cancel_left] at hbound
  exact originalQuaternionic_residual_cost_minimum (m := m) ξ η lam hlam hbound hprefix

/-- For the original site cutoff, dominance and the bound on the retained
row follow from the original compact rows. Only the diagonal restriction
inequalities remain as hypotheses of this norm comparison. -/
theorem original_retained_cost_minimum {p q : ℕ} (α : Weight p) (β : Weight q)
    (hβ : Antitone β) (hab : zeroLength β ≤ zeroLength α) :
    let a := zeroLength α
    let s := retainedRank β a
    let hsa := (retainedRank_bounds hβ hab).2.1
    let hs := (retainedRank_bounds hβ hab).2.2
    let lam := tailWeight β hs
    ∀ (ξ : Weight a) (η : Weight s),
      (∀ j, j ≤ s → prefixSum (fun i ↦ (lam i : ℤ)) j ≤
        prefixSum (fun i ↦ (ξ (Fin.castLE hsa i) : ℤ) + η i) j) →
      (originalQuaternionicCompactWeightData a s).cost
          (originalQuaternionicRowWeight a s (0 : Weight a) lam) ≤
        (originalQuaternionicCompactWeightData a s).cost
          (originalQuaternionicRowWeight a s ξ η) := by
  intro a s hsa hs lam ξ η hprefix
  exact originalQuaternionic_residual_cost_minimum_of_le hsa ξ η lam
    (retained_weight_bound hβ hab).1 (retained_weight_bound hβ hab).2 hprefix

end ClassicalFPP.SectionFive
