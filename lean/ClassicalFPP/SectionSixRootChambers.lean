import ClassicalFPP.SectionSixRootGeometry

/-! The chambers and positive systems determined by the orthogonal root sets. -/

noncomputable section
open Module Langlands.RootData
open scoped Classical BigOperators
set_option maxHeartbeats 800000

namespace ClassicalFPP.SectionSix

def orthogonalWeightFunctional {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) (x : Fin n → ℝ) : V →ₗ[ℝ] ℝ :=
  ∑ i, x i • e.coord i

theorem orthogonalWeightFunctional_basis
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) (x : Fin n → ℝ) (i : Fin n) :
    orthogonalWeightFunctional e x (e i) = x i := by
  simp [orthogonalWeightFunctional, Basis.coord_apply, Finsupp.single_apply, mul_ite]

theorem orthogonalWeightFunctional_longRoot
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) (x : Fin n → ℝ) (p : OrthogonalPositivePair n) :
    orthogonalWeightFunctional e x (orthogonalPositiveLongRoot e p) =
      x p.1 + orthogonalRootSign p.2.2 * x p.2.1.val := by
  simp [orthogonalPositiveLongRoot, orthogonalWeightFunctional_basis]

theorem orthogonal_long_chamber_iff
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) (x : Fin n → ℝ) :
    (∀ α ∈ orthogonalPositiveLongRoots e, 0 ≤ orthogonalWeightFunctional e x α) ↔
      ∀ i j, i < j → |x j| ≤ x i := by
  constructor
  · intro hx i j hij
    have hm := hx _ (Finset.mem_image.mpr
      ⟨(⟨i, ⟨j, hij⟩, false⟩ : OrthogonalPositivePair n), Finset.mem_univ _, rfl⟩)
    have hp := hx _ (Finset.mem_image.mpr
      ⟨(⟨i, ⟨j, hij⟩, true⟩ : OrthogonalPositivePair n), Finset.mem_univ _, rfl⟩)
    simp only [orthogonalWeightFunctional_longRoot, orthogonalRootSign, Bool.false_eq_true,
      if_false, if_true, neg_one_mul, one_mul] at hm hp
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hx α hα
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hα
    rcases abs_le.mp (hx p.1 p.2.1.val p.2.1.property) with ⟨hl, hu⟩
    rw [orthogonalWeightFunctional_longRoot]
    cases hp : p.2.2 <;> simp [orthogonalRootSign, hp] <;> linarith

theorem orthogonal_short_long_chamber_iff
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) (x : Fin n → ℝ) :
    (∀ α ∈ orthogonalPositiveShortRoots e ∪ orthogonalPositiveLongRoots e,
      0 ≤ orthogonalWeightFunctional e x α) ↔ Antitone x ∧ ∀ i, 0 ≤ x i := by
  constructor
  · intro hx
    have hn (i) : 0 ≤ x i := by
      have h := hx (e i) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      simpa only [orthogonalWeightFunctional_basis] using h
    have hl := (orthogonal_long_chamber_iff e x).mp
      (fun α hα ↦ hx α (Finset.mem_union_right _ hα))
    refine ⟨?_, hn⟩
    intro i j hij
    rcases hij.eq_or_lt with he | he
    · subst j
      exact le_rfl
    · exact (le_abs_self _).trans (hl i j he)
  · rintro ⟨hx, hn⟩ α hα
    rcases Finset.mem_union.mp hα with hs | hl
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      simpa only [orthogonalWeightFunctional_basis] using hn i
    · apply (orthogonal_long_chamber_iff e x).mpr _ α hl
      intro i j hij
      rw [abs_of_nonneg (hn j)]
      exact hx hij.le

theorem orthogonal_long_chamber_typeD_iff
    {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (∀ i j, i < j → |x j| ≤ x i) ↔
      Antitone (fun i : Fin n ↦ x i.castSucc) ∧
        ∀ i : Fin n, |x (Fin.last n)| ≤ x i.castSucc := by
  constructor
  · intro hx
    refine ⟨?_, fun i ↦ hx i.castSucc (Fin.last n) (Fin.castSucc_lt_last i)⟩
    intro i j hij
    rcases hij.eq_or_lt with he | he
    · subst j
      exact le_rfl
    · exact (le_abs_self _).trans (hx i.castSucc j.castSucc he)
  · rintro ⟨hx, hend⟩ i j hij
    have hi : i ≠ Fin.last n := ne_of_lt (hij.trans_le (Fin.le_last j))
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    by_cases hj : j = Fin.last n
    · subst j
      exact hend i
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      have hn : 0 ≤ x j.castSucc := (abs_nonneg _).trans (hend j)
      rw [abs_of_nonneg hn]
      exact hx (Fin.castSucc_le_castSucc_iff.mp hij.le)

theorem mem_orthogonalPositiveLongRoots_iff
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) (h : Fin n → ℝ) (hanti : StrictAnti h)
    (hpos : ∀ i, 0 < h i) (v : V) :
    v ∈ orthogonalPositiveLongRoots e ↔
      v ∈ rootSetD e ∧ 0 < orthogonalWeightFunctional e h v := by
  constructor
  · intro hv
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
    refine ⟨⟨p.1, p.2.1.val, ne_of_lt p.2.1.property, 1, orthogonalRootSign p.2.2,
      Or.inl rfl, ?_, ?_⟩, ?_⟩
    · cases p.2.2 <;> simp [orthogonalRootSign]
    · simp [orthogonalPositiveLongRoot]
    · rw [orthogonalWeightFunctional_longRoot]
      have hh := hanti p.2.1.property
      have hi := hpos p.1
      have hj := hpos p.2.1.val
      cases hp : p.2.2 <;> simp [orthogonalRootSign, hp] <;> linarith
  · rintro ⟨⟨i, j, hij, ε, η, hε, hη, rfl⟩, hv⟩
    simp only [map_add, map_smul, orthogonalWeightFunctional_basis, smul_eq_mul] at hv
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hh := hanti hij
      rcases hε with rfl | rfl <;> rcases hη with rfl | rfl
      · refine Finset.mem_image.mpr ⟨(⟨i, ⟨j, hij⟩, true⟩ : OrthogonalPositivePair n), Finset.mem_univ _, ?_⟩
        simp [orthogonalPositiveLongRoot, orthogonalRootSign]
      · refine Finset.mem_image.mpr ⟨(⟨i, ⟨j, hij⟩, false⟩ : OrthogonalPositivePair n), Finset.mem_univ _, ?_⟩
        simp [orthogonalPositiveLongRoot, orthogonalRootSign]
      · exfalso
        linarith
      · exfalso
        linarith [hpos i, hpos j]
    · have hh := hanti hji
      rcases hε with rfl | rfl <;> rcases hη with rfl | rfl
      · refine Finset.mem_image.mpr ⟨(⟨j, ⟨i, hji⟩, true⟩ : OrthogonalPositivePair n), Finset.mem_univ _, ?_⟩
        simp [orthogonalPositiveLongRoot, orthogonalRootSign, add_comm]
      · exfalso
        linarith
      · refine Finset.mem_image.mpr ⟨(⟨j, ⟨i, hji⟩, false⟩ : OrthogonalPositivePair n), Finset.mem_univ _, ?_⟩
        simp [orthogonalPositiveLongRoot, orthogonalRootSign, add_comm]
      · exfalso
        linarith [hpos i, hpos j]

theorem mem_orthogonalPositiveShortLongRoots_iff
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Basis (Fin n) ℝ V) (h : Fin n → ℝ) (hanti : StrictAnti h)
    (hpos : ∀ i, 0 < h i) (v : V) :
    v ∈ orthogonalPositiveShortRoots e ∪ orthogonalPositiveLongRoots e ↔
      v ∈ rootSetB e ∧ 0 < orthogonalWeightFunctional e h v := by
  constructor
  · intro hv
    rcases Finset.mem_union.mp hv with hs | hl
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨Or.inl ⟨i, 1, Or.inl rfl, by simp⟩,
        by simpa only [orthogonalWeightFunctional_basis] using hpos i⟩
    · obtain ⟨hr, hp⟩ := (mem_orthogonalPositiveLongRoots_iff e h hanti hpos v).mp hl
      exact ⟨Or.inr hr, hp⟩
  · rintro ⟨(⟨i, ε, hε, rfl⟩ | hr), hp⟩
    · rcases hε with rfl | rfl
      · simp only [one_smul]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      · have hi := hpos i
        simp only [map_smul, orthogonalWeightFunctional_basis, smul_eq_mul, neg_one_mul] at hp
        linarith
    · exact Finset.mem_union_right _ ((mem_orthogonalPositiveLongRoots_iff e h hanti hpos v).mpr ⟨hr, hp⟩)

end ClassicalFPP.SectionSix
