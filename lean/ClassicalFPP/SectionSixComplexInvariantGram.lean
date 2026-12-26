import ClassicalFPP.SectionSixComplexCoroots

/-! Invariant complex Gram identities forced by the actual orthogonal roots. -/

noncomputable section
open Module Langlands.RootData
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {ι I V N : Type*} [Finite ι] [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup N] [Module ℂ N]

theorem complex_orthogonal_invariantForm_diagonal_eq (P : RootPairing ι ℂ V N) [P.IsRootSystem]
    (B : P.InvariantForm) (E : Type*) (e : Basis I ℂ V)
    (he : Set.range P.root = compactRowCoordinateRoots E e) (i j : I) :
    B.form (e i) (e i) = B.form (e j) (e j) := by
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨α, hα⟩ : ∃ α, P.root α = e i - e j := by
    change e i - e j ∈ Set.range P.root
    rw [he]
    exact ⟨sub_ne_zero.mpr (fun h ↦ hij (e.injective h)), Or.inr ⟨i, j, hij, Or.inl rfl⟩⟩
  have h := complex_invariantForm_two_mul_apply_root P B α (e i)
  rw [hα, complex_orthogonal_difference_corootFunctional P E e he α i j hij hα] at h
  have hc : (e.coord i - e.coord j) (e i) = 1 := by
    simp [Basis.coord_apply, Finsupp.single_apply, hij, Ne.symm hij]
  rw [hc] at h
  simp only [map_sub, LinearMap.sub_apply] at h
  rw [← B.symm.eq (e i) (e j)] at h
  linear_combination h

theorem complex_typeB_invariantForm_off_diagonal (P : RootPairing ι ℂ V N) [P.IsRootSystem]
    (B : P.InvariantForm) (E : Type*) (e : Basis I ℂ V)
    (he : Set.range P.root = compactRowCoordinateRoots E e) (hE : Nonempty E)
    (i j : I) (hij : i ≠ j) : B.form (e i) (e j) = 0 := by
  obtain ⟨α, hα⟩ : ∃ α, P.root α = e j := by
    change e j ∈ Set.range P.root
    rw [he]
    exact ⟨e.ne_zero j, Or.inl ⟨hE, j, Or.inl rfl⟩⟩
  have h := complex_invariantForm_two_mul_apply_root P B α (e i)
  rw [hα, complex_orthogonal_short_corootFunctional P E e he α j hα] at h
  have hc : (2 • e.coord j) (e i) = 0 := by
    simp [Basis.coord_apply, Finsupp.single_apply, hij, Ne.symm hij]
  rw [hc, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem complex_orthogonal_invariantForm_off_diagonal_of_third
    (P : RootPairing ι ℂ V N) [P.IsRootSystem] (B : P.InvariantForm) (E : Type*) (e : Basis I ℂ V)
    (he : Set.range P.root = compactRowCoordinateRoots E e)
    (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : B.form (e i) (e j) = 0 := by
  obtain ⟨α, hα⟩ : ∃ α, P.root α = e j - e k := by
    change e j - e k ∈ Set.range P.root
    rw [he]
    exact ⟨sub_ne_zero.mpr (fun h ↦ hjk (e.injective h)), Or.inr ⟨j, k, hjk, Or.inl rfl⟩⟩
  obtain ⟨β, hβ⟩ : ∃ β, P.root β = e j + e k := by
    change e j + e k ∈ Set.range P.root
    rw [he]
    exact ⟨basis_pair_sum_ne_zero e j k hjk, Or.inr ⟨j, k, hjk, Or.inr (Or.inl rfl)⟩⟩
  have h₁ := complex_invariantForm_two_mul_apply_root P B α (e i)
  have h₂ := complex_invariantForm_two_mul_apply_root P B β (e i)
  rw [hα, complex_orthogonal_difference_corootFunctional P E e he α j k hjk hα] at h₁
  rw [hβ, complex_orthogonal_sum_corootFunctional P E e he β j k hjk hβ] at h₂
  have hc₁ : (e.coord j - e.coord k) (e i) = 0 := by
    simp [Basis.coord_apply, Finsupp.single_apply, hij, Ne.symm hij, hik, Ne.symm hik]
  have hc₂ : (e.coord j + e.coord k) (e i) = 0 := by
    simp [Basis.coord_apply, Finsupp.single_apply, hij, Ne.symm hij, hik, Ne.symm hik]
  rw [hc₁, zero_mul, map_sub] at h₁
  rw [hc₂, zero_mul, map_add] at h₂
  linear_combination (1 / 4 : ℂ) * h₁ + (1 / 4 : ℂ) * h₂

theorem exists_third_index_of_card_ge_three {I : Type*} [Fintype I] [DecidableEq I]
    (hn : 3 ≤ Fintype.card I) (i j : I) : ∃ k : I, k ≠ i ∧ k ≠ j := by
  by_contra! h
  have hs : (Finset.univ : Finset I) ⊆ {i, j} := by
    intro k _
    by_cases hi : k = i
    · simp [hi]
    · simp [h k hi]
  have hc := Finset.card_le_card hs
  have hp : ({i, j} : Finset I).card ≤ 2 := by
    by_cases hi : i = j <;> simp [hi]
  simp only [Finset.card_univ] at hc
  omega

theorem complex_orthogonal_invariantForm_off_diagonal
    (P : RootPairing ι ℂ V N) [P.IsRootSystem] (B : P.InvariantForm) (E : Type*) (e : Basis I ℂ V)
    (he : Set.range P.root = compactRowCoordinateRoots E e) (hn : 3 ≤ Fintype.card I)
    (i j : I) (hij : i ≠ j) : B.form (e i) (e j) = 0 := by
  obtain ⟨k, hki, hkj⟩ := exists_third_index_of_card_ge_three hn i j
  exact complex_orthogonal_invariantForm_off_diagonal_of_third P B E e he i j k hij
    (Ne.symm hki) (Ne.symm hkj)

end ClassicalFPP.SectionSix
