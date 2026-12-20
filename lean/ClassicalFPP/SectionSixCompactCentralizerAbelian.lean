import ClassicalFPP.SectionSixCompactCentralizerSupport

/-! Abelianness of the full compact-Cartan centralizer and its theta projection. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

section Matrices

variable {J : Type*} [Fintype J] [DecidableEq J]
  (opp : J → J) (ho : Function.Involutive opp)

include ho in
theorem pairedFixedBlockMatrices_mul_comm
    (X Y : skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
    (hX : ∀ i j, i ≠ j → ¬ (opp i = i ∧ opp j = j) → X.val i j = 0)
    (hY : ∀ i j, i ≠ j → ¬ (opp i = i ∧ opp j = j) → Y.val i j = 0)
    (hfixed : ∀ i j k, opp i = i → opp j = j → opp k = k → i ≠ j → k = i ∨ k = j) :
    X.val * Y.val = Y.val * X.val := by
  ext i j
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · subst k
      exact mul_comm _ _
    · by_cases hfix : opp i = i ∧ opp k = k
      · have hx : X.val k i = -X.val i k := by
          simpa only [hfix.1, hfix.2] using
            (mem_orthogonalPairingLieAlgebra_iff opp ho X.val).mp X.property i k
        have hy : Y.val k i = -Y.val i k := by
          simpa only [hfix.1, hfix.2] using
            (mem_orthogonalPairingLieAlgebra_iff opp ho Y.val).mp Y.property i k
        rw [hx, hy]
        ring
      · rw [hX i k hik hfix, hY i k hik hfix, zero_mul, zero_mul]
  · by_cases hik : i = k
    · subst k
      by_cases hi : opp i = i
      · rw [orthogonalPairing_fixed_diagonal_zero opp ho X i hi,
          orthogonalPairing_fixed_diagonal_zero opp ho Y i hi, zero_mul, zero_mul]
      · have hn : ¬ (opp i = i ∧ opp j = j) := fun h ↦ hi h.1
        rw [hX i j hij hn, hY i j hij hn, mul_zero, mul_zero]
    · by_cases hkj : k = j
      · subst k
        by_cases hj : opp j = j
        · rw [orthogonalPairing_fixed_diagonal_zero opp ho X j hj,
            orthogonalPairing_fixed_diagonal_zero opp ho Y j hj, mul_zero, mul_zero]
        · have hn : ¬ (opp i = i ∧ opp j = j) := fun h ↦ hj h.2
          rw [hX i j hij hn, hY i j hij hn, zero_mul, zero_mul]
      · by_cases hfix : opp i = i ∧ opp k = k
        · have hn : ¬ (opp k = k ∧ opp j = j) := by
            intro hk
            rcases hfixed i j k hfix.1 hk.2 hfix.2 hij with hki | hkj'
            · exact hik hki.symm
            · exact hkj hkj'
          rw [hX k j hkj hn, hY k j hkj hn, mul_zero, mul_zero]
        · rw [hX i k hik hfix, hY i k hik hfix, zero_mul, zero_mul]

theorem pairedDiagonalFamilyCentralizer_isLieAbelian {ι : Type*}
    (d : ι → J → ℂ) (hd : ∀ t i, d t (opp i) = -d t i)
    (hsep : ∀ i j, i ≠ j → ¬ (opp i = i ∧ opp j = j) → ∃ t, d t i ≠ d t j)
    (hfixed : ∀ i j k, opp i = i → opp j = j → opp k = k → i ≠ j → k = i ∨ k = j) :
    IsLieAbelian (pairedDiagonalFamilyCentralizer opp ho d hd) := by
  refine ⟨?_⟩
  intro X Y
  apply Subtype.ext
  apply Subtype.ext
  change X.val.val * Y.val.val - Y.val.val * X.val.val = 0
  apply sub_eq_zero.mpr
  exact pairedFixedBlockMatrices_mul_comm opp ho X.val Y.val
    (fun i j hij hfix ↦ pairedDiagonalFamily_entry_zero opp ho d hd X.val X.property i j (hsep i j hij hfix))
    (fun i j hij hfix ↦ pairedDiagonalFamily_entry_zero opp ho d hd Y.val Y.property i j (hsep i j hij hfix)) hfixed

end Matrices

variable (E I F K : Type*) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

def signaturePairedCompactCentralizer : LieSubalgebra ℂ
    (skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (orthogonalCompactOpposite E I F K))) :=
  pairedDiagonalFamilyCentralizer (orthogonalCompactOpposite E I F K)
    (orthogonalCompactOpposite_involutive E I F K) signatureCartanDiagonalCoordinate
      signatureCartanDiagonalCoordinate_opposite

theorem signaturePairedCompactCentralizer_isLieAbelian [Subsingleton E] [Subsingleton F] :
    IsLieAbelian (signaturePairedCompactCentralizer E I F K) :=
  pairedDiagonalFamilyCentralizer_isLieAbelian _ (orthogonalCompactOpposite_involutive E I F K) _ _
    (signatureCartanDiagonalCoordinate_separates_nonfixed) (signature_fixed_no_third)

theorem signaturePairedCompactCentralizer_entry_zero [Subsingleton E] [Subsingleton F]
    (X : skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (orthogonalCompactOpposite E I F K)))
    (hX : X ∈ signaturePairedCompactCentralizer E I F K) (i j : OrthogonalCompactIndex E I F K)
    (hij : i ≠ j)
    (hfix : ¬ (orthogonalCompactOpposite E I F K i = i ∧ orthogonalCompactOpposite E I F K j = j)) :
    X.val i j = 0 :=
  pairedDiagonalFamily_entry_zero _ (orthogonalCompactOpposite_involutive E I F K) _ _ X hX i j
    (signatureCartanDiagonalCoordinate_separates_nonfixed i j hij hfix)

theorem signature_fixed_same_color_eq [Subsingleton E] [Subsingleton F]
    (i j : OrthogonalCompactIndex E I F K)
    (hi : orthogonalCompactOpposite E I F K i = i)
    (hj : orthogonalCompactOpposite E I F K j = j)
    (hc : orthogonalRowColor E I F K i = orthogonalRowColor E I F K j) : i = j := by
  obtain ⟨i', rfl⟩ := (signature_fixed_iff_unpaired i).mp hi
  obtain ⟨j', rfl⟩ := (signature_fixed_iff_unpaired j).mp hj
  rcases i' with i' | i' <;> rcases j' with j' | j'
  · exact congrArg (fun x ↦ Sum.inl (Sum.inl x)) (Subsingleton.elim i' j')
  · exact Bool.noConfusion hc
  · exact Bool.noConfusion hc
  · exact congrArg (fun x ↦ Sum.inr (Sum.inl x)) (Subsingleton.elim i' j')

theorem signaturePairedCompactCentralizer_theta_average [Subsingleton E] [Subsingleton F]
    (X : skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (orthogonalCompactOpposite E I F K)))
    (hX : X ∈ signaturePairedCompactCentralizer E I F K) :
    (1 / 2 : ℂ) • (X.val + matrixTheta (orthogonalRowColor E I F K) X.val) = Matrix.diagonal X.val.diag := by
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    change (1 / 2 : ℂ) * (X.val i i +
      (rowSign (orthogonalRowColor E I F K i) * rowSign (orthogonalRowColor E I F K i)) * X.val i i) = X.val i i
    cases orthogonalRowColor E I F K i <;> simp [rowSign] <;> ring
  · rw [Matrix.diagonal_apply_ne _ hij]
    by_cases hfix : orthogonalCompactOpposite E I F K i = i ∧ orthogonalCompactOpposite E I F K j = j
    · have hc : orthogonalRowColor E I F K i ≠ orthogonalRowColor E I F K j :=
        fun hc ↦ hij (signature_fixed_same_color_eq E I F K i j hfix.1 hfix.2 hc)
      have hs : rowSign (orthogonalRowColor E I F K i) * rowSign (orthogonalRowColor E I F K j) = -1 := by
        cases hi : orthogonalRowColor E I F K i <;> cases hj : orthogonalRowColor E I F K j <;> simp_all [rowSign]
      change (1 / 2 : ℂ) * (X.val i j +
        (rowSign (orthogonalRowColor E I F K i) * rowSign (orthogonalRowColor E I F K j)) * X.val i j) = 0
      rw [hs]
      ring
    · have hz := signaturePairedCompactCentralizer_entry_zero E I F K X hX i j hij hfix
      simp [matrixTheta, hz]

end ClassicalFPP.SectionSix
