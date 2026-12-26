import ClassicalFPP.SectionSixCoordinateCoroots
import ClassicalFPP.SectionSixRootProjection

/-! Invariant forms in the orthogonal Cartan coordinates. -/

noncomputable section
open Module Langlands.RootData
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionSix

variable {ι I V N : Type*} [Finite ι] [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N]

theorem invariantForm_diagonal_eq_of_difference_root (P : RootPairing ι ℝ V N)
    (B : P.InvariantForm) (e : Basis I ℝ V) (α : ι) (i j : I) (hij : i ≠ j)
    (hα : P.root α = e i - e j) (hf : P.coroot' α = e.coord i - e.coord j) :
    B.form (e i) (e i) = B.form (e j) (e j) := by
  have he := invariantForm_two_mul_apply_root P B α (e i)
  rw [hα, hf] at he
  have hc : (e.coord i - e.coord j) (e i) = 1 := by
    simp [Basis.coord_apply, Finsupp.single_apply, hij, hij.symm]
  have hs : B.form (e i) (e j) = B.form (e j) (e i) := B.symm.eq _ _
  rw [hc] at he
  simp only [map_sub, LinearMap.sub_apply] at he
  linarith

theorem typeB_invariantForm_off_diagonal (P : RootPairing ι ℝ V N) [P.IsRootSystem]
    (B : P.InvariantForm) (e : Basis I ℝ V) (he : Set.range P.root = rootSetB e)
    (i j : I) (hij : i ≠ j) : B.form (e i) (e j) = 0 := by
  obtain ⟨α, hα⟩ : ∃ α, P.root α = e j := by
    change e j ∈ Set.range P.root
    rw [he]
    exact Or.inl ⟨j, 1, Or.inl rfl, by simp⟩
  have hf := typeB_short_corootFunctional P e he α j hα
  have h := invariantForm_two_mul_apply_root P B α (e i)
  rw [hα, hf] at h
  have hc : (2 • e.coord j) (e i) = 0 := by
    simp [Basis.coord_apply, Finsupp.single_apply, hij, hij.symm]
  rw [hc, zero_mul] at h
  linarith

theorem typeB_invariantForm_diagonal_eq (P : RootPairing ι ℝ V N) [P.IsRootSystem]
    (B : P.InvariantForm) (e : Basis I ℝ V) (he : Set.range P.root = rootSetB e)
    (i j : I) : B.form (e i) (e i) = B.form (e j) (e j) := by
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨α, hα⟩ : ∃ α, P.root α = e i - e j := by
    change e i - e j ∈ Set.range P.root
    rw [he]
    exact Or.inr ⟨i, j, hij, 1, -1, Or.inl rfl, Or.inr rfl, by simp [sub_eq_add_neg]⟩
  exact invariantForm_diagonal_eq_of_difference_root P B e α i j hij hα
    (typeB_difference_corootFunctional P e he α i j hij hα)

theorem typeD_invariantForm_diagonal_eq (P : RootPairing ι ℝ V N) [P.IsRootSystem]
    (B : P.InvariantForm) (e : Basis I ℝ V) (he : Set.range P.root = rootSetD e)
    (i j : I) : B.form (e i) (e i) = B.form (e j) (e j) := by
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨α, hα⟩ : ∃ α, P.root α = e i - e j := by
    change e i - e j ∈ Set.range P.root
    rw [he]
    exact ⟨i, j, hij, 1, -1, Or.inl rfl, Or.inr rfl, by simp [sub_eq_add_neg]⟩
  exact invariantForm_diagonal_eq_of_difference_root P B e α i j hij hα
    (typeD_difference_corootFunctional P e he α i j hij hα)

theorem typeD_invariantForm_off_diagonal_of_third (P : RootPairing ι ℝ V N) [P.IsRootSystem]
    (B : P.InvariantForm) (e : Basis I ℝ V) (he : Set.range P.root = rootSetD e)
    (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    B.form (e i) (e j) = 0 := by
  obtain ⟨α, hα⟩ : ∃ α, P.root α = e j - e k := by
    change e j - e k ∈ Set.range P.root
    rw [he]
    exact ⟨j, k, hjk, 1, -1, Or.inl rfl, Or.inr rfl, by simp [sub_eq_add_neg]⟩
  obtain ⟨β, hβ⟩ : ∃ β, P.root β = e j + e k := by
    change e j + e k ∈ Set.range P.root
    rw [he]
    exact ⟨j, k, hjk, 1, 1, Or.inl rfl, Or.inl rfl, by simp⟩
  have h₁ := invariantForm_two_mul_apply_root P B α (e i)
  have h₂ := invariantForm_two_mul_apply_root P B β (e i)
  rw [hα, typeD_difference_corootFunctional P e he α j k hjk hα] at h₁
  rw [hβ, typeD_sum_corootFunctional P e he β j k hjk hβ] at h₂
  have hc₁ : (e.coord j - e.coord k) (e i) = 0 := by
    simp [Basis.coord_apply, Finsupp.single_apply, hij, hij.symm, hik, hik.symm]
  have hc₂ : (e.coord j + e.coord k) (e i) = 0 := by
    simp [Basis.coord_apply, Finsupp.single_apply, hij, hij.symm, hik, hik.symm]
  rw [hc₁, zero_mul, map_sub] at h₁
  rw [hc₂, zero_mul, map_add] at h₂
  linarith

theorem fin_exists_third {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  by_contra! h
  have hs : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := by
    intro k _
    by_cases hi : k = i
    · simp [hi]
    · simp [h k hi]
  have hc := Finset.card_le_card hs
  have hp : ({i, j} : Finset (Fin n)).card ≤ 2 := by
    by_cases hi : i = j <;> simp [hi]
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega

theorem typeD_invariantForm_off_diagonal {n : ℕ} (hn : 3 ≤ n)
    (P : RootPairing ι ℝ V N) [P.IsRootSystem] (B : P.InvariantForm)
    (e : Basis (Fin n) ℝ V) (he : Set.range P.root = rootSetD e)
    (i j : Fin n) (hij : i ≠ j) : B.form (e i) (e j) = 0 := by
  obtain ⟨k, hki, hkj⟩ := fin_exists_third hn i j
  exact typeD_invariantForm_off_diagonal_of_third P B e he i j k hij (Ne.symm hki) (Ne.symm hkj)

def orthogonalCoordinateForm {n : ℕ} (e : Basis (Fin n) ℝ V) : LinearMap.BilinForm ℝ V where
  toFun x := orthogonalWeightFunctional e (e.equivFun x)
  map_add' x y := by
    simp only [orthogonalWeightFunctional, map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [orthogonalWeightFunctional, map_smul, Pi.smul_apply, smul_smul, Finset.smul_sum]
    rfl

theorem orthogonalCoordinateForm_apply {n : ℕ} (e : Basis (Fin n) ℝ V) (x y : V) :
    orthogonalCoordinateForm e x y = ∑ i, e.equivFun x i * e.equivFun y i := by
  change (∑ i, e.equivFun x i • e.coord i) y = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

theorem bilinearForm_eq_coordinateForm_of_basis {n : ℕ} (B : LinearMap.BilinForm ℝ V)
    (e : Basis (Fin n) ℝ V) (c : ℝ)
    (he : ∀ i j, B (e i) (e j) = if i = j then c else 0) :
    B = c • orthogonalCoordinateForm e := by
  apply e.ext
  intro i
  apply e.ext
  intro j
  change B (e i) (e j) = c * orthogonalWeightFunctional e (e.equivFun (e i)) (e j)
  rw [orthogonalWeightFunctional_basis]
  simp only [he, Basis.equivFun_apply, Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp_all

theorem typeB_invariantForm_eq_coordinateForm {n : ℕ} (P : RootPairing ι ℝ V N) [P.IsRootSystem]
    (B : P.InvariantForm) (e : Basis (Fin n) ℝ V) (he : Set.range P.root = rootSetB e)
    (i₀ : Fin n) : B.form = B.form (e i₀) (e i₀) • orthogonalCoordinateForm e := by
  apply bilinearForm_eq_coordinateForm_of_basis
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [if_pos rfl]
    exact typeB_invariantForm_diagonal_eq P B e he i i₀
  · rw [if_neg hij]
    exact typeB_invariantForm_off_diagonal P B e he i j hij

theorem typeD_invariantForm_eq_coordinateForm {n : ℕ} (hn : 3 ≤ n)
    (P : RootPairing ι ℝ V N) [P.IsRootSystem] (B : P.InvariantForm)
    (e : Basis (Fin n) ℝ V) (he : Set.range P.root = rootSetD e) (i₀ : Fin n) :
    B.form = B.form (e i₀) (e i₀) • orthogonalCoordinateForm e := by
  apply bilinearForm_eq_coordinateForm_of_basis
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [if_pos rfl]
    exact typeD_invariantForm_diagonal_eq P B e he i i₀
  · rw [if_neg hij]
    exact typeD_invariantForm_off_diagonal hn P B e he i j hij

end ClassicalFPP.SectionSix
