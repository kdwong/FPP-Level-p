import ClassicalFPP.SectionSixRankTwoMetric

/-! Projections for every positive invariant orthogonal root form, in every rank. -/

noncomputable section
open Module Langlands.RootData
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem empty_rootProjection_eq_source {n : ℕ} (e : Basis (Fin n) ℝ V) (ν p : V)
    (hproj : IsOrthogonalRootProjection e ∅ ν p) : p = ν := by
  have hm := hproj.2 ν (by simp)
  have hsum : (∑ i, (e.equivFun p i - e.equivFun ν i) ^ 2) ≤ 0 := by
    simpa only [orthogonalCoordinateNorm, map_sub, Pi.sub_apply, sub_self, map_zero,
      Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] using hm
  apply e.equivFun.injective
  funext i
  have hsq := Finset.single_le_sum (fun j _ ↦ sq_nonneg (e.equivFun p j - e.equivFun ν j))
    (Finset.mem_univ i)
  have hz : (e.equivFun p i - e.equivFun ν i) ^ 2 = 0 :=
    le_antisymm (hsq.trans hsum) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

variable {ι N : Type*} [Finite ι] [AddCommGroup N] [Module ℝ N]

theorem typeD_rootProjection_of_invariantForm {n : ℕ} (P : RootPairing ι ℝ V N)
    [P.IsRootSystem] (B : P.InvariantForm) (e : Basis (Fin n) ℝ V)
    (he : Set.range P.root = rootSetD e)
    (hpos : ∀ x : V, x ≠ 0 → 0 < B.form x x) (ν p : V)
    (hproj : IsOrthogonalRootProjection e (orthogonalPositiveLongRoots e) ν p) :
    IsBilinearRootProjection B.form (orthogonalPositiveLongRoots e) ν p := by
  by_cases hsmall : n ≤ 1
  · have hempty := orthogonalLongRoots_empty_of_rank_le_one hsmall e
    rw [hempty] at hproj ⊢
    have heq := empty_rootProjection_eq_source e ν p hproj
    subst p
    constructor
    · simp
    · intro η _
      have hnonneg : 0 ≤ B.form (ν - η) (ν - η) := by
        by_cases hz : ν - η = 0
        · simp only [hz, map_zero, LinearMap.zero_apply, le_refl]
        · exact (hpos _ hz).le
      simpa only [sub_self, map_zero, LinearMap.zero_apply] using hnonneg
  by_cases htwo : n = 2
  · subst n
    have hsym : B.form.IsSymm := ⟨fun x y ↦ B.symm.eq x y⟩
    exact rank_two_rootProjection_of_positive_form B.form hsym e
      (typeD_invariantForm_diagonal_eq P B e he 1 0) hpos ν p hproj
  · exact typeD_rootProjection_of_invariantForm_of_rank_ge_three (by omega) P B e he hpos ν p hproj

theorem positive_root_finset_B_iff (P : RootPairing ι ℝ V N)
    {n : ℕ} (e : Basis (Fin n) ℝ V) (he : Set.range P.root = rootSetB e)
    (h : Fin n → ℝ) (hh : StrictAnti h) (hhpos : ∀ i, 0 < h i) (v : V) :
    v ∈ orthogonalPositiveShortRoots e ∪ orthogonalPositiveLongRoots e ↔
      ∃ α, 0 < orthogonalWeightFunctional e h (P.root α) ∧ P.root α = v := by
  rw [mem_orthogonalPositiveShortLongRoots_iff e h hh hhpos]
  constructor
  · rintro ⟨hv, hpos⟩
    rw [← he] at hv
    obtain ⟨α, rfl⟩ := hv
    exact ⟨α, hpos, rfl⟩
  · rintro ⟨α, hpos, rfl⟩
    exact ⟨by rw [← he]; exact Set.mem_range_self α, hpos⟩

theorem positive_root_finset_D_iff (P : RootPairing ι ℝ V N)
    {n : ℕ} (e : Basis (Fin n) ℝ V) (he : Set.range P.root = rootSetD e)
    (h : Fin n → ℝ) (hh : StrictAnti h) (hhpos : ∀ i, 0 < h i) (v : V) :
    v ∈ orthogonalPositiveLongRoots e ↔
      ∃ α, 0 < orthogonalWeightFunctional e h (P.root α) ∧ P.root α = v := by
  rw [mem_orthogonalPositiveLongRoots_iff e h hh hhpos]
  constructor
  · rintro ⟨hv, hpos⟩
    rw [← he] at hv
    obtain ⟨α, rfl⟩ := hv
    exact ⟨α, hpos, rfl⟩
  · rintro ⟨α, hpos, rfl⟩
    exact ⟨by rw [← he]; exact Set.mem_range_self α, hpos⟩

theorem typeB_rootSystemProjection_of_invariantForm {n : ℕ} (P : RootPairing ι ℝ V N)
    [P.IsRootSystem] (B : P.InvariantForm) (e : Basis (Fin n) ℝ V)
    (he : Set.range P.root = rootSetB e)
    (hpos : ∀ x : V, x ≠ 0 → 0 < B.form x x)
    (h : Fin n → ℝ) (hh : StrictAnti h) (hhpos : ∀ i, 0 < h i) (ν p : V)
    (hproj : IsOrthogonalRootProjection e
      (orthogonalPositiveShortRoots e ∪ orthogonalPositiveLongRoots e) ν p) :
    IsRootSystemProjection P B (fun α ↦ 0 < orthogonalWeightFunctional e h (P.root α)) ν p := by
  exact rootSystemProjection_of_positive_root_finset P B _ _
    (positive_root_finset_B_iff P e he h hh hhpos) ν p
    (typeB_rootProjection_of_invariantForm P B e he hpos ν p hproj)

theorem typeD_rootSystemProjection_of_invariantForm {n : ℕ} (P : RootPairing ι ℝ V N)
    [P.IsRootSystem] (B : P.InvariantForm) (e : Basis (Fin n) ℝ V)
    (he : Set.range P.root = rootSetD e)
    (hpos : ∀ x : V, x ≠ 0 → 0 < B.form x x)
    (h : Fin n → ℝ) (hh : StrictAnti h) (hhpos : ∀ i, 0 < h i) (ν p : V)
    (hproj : IsOrthogonalRootProjection e (orthogonalPositiveLongRoots e) ν p) :
    IsRootSystemProjection P B (fun α ↦ 0 < orthogonalWeightFunctional e h (P.root α)) ν p := by
  exact rootSystemProjection_of_positive_root_finset P B _ _
    (positive_root_finset_D_iff P e he h hh hhpos) ν p
    (typeD_rootProjection_of_invariantForm P B e he hpos ν p hproj)

end ClassicalFPP.SectionSix
