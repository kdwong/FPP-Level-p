import ClassicalFPP.SectionSixInvariantMetric

/-! Chamber projections for the invariant Cartan form, with its normalization derived. -/

noncomputable section
open Module Langlands.RootData
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def IsBilinearRootProjection (B : LinearMap.BilinForm ℝ V) (roots : Finset V)
    (ν target : V) : Prop :=
  (∀ α ∈ roots, 0 ≤ B target α) ∧
    ∀ η, (∀ α ∈ roots, 0 ≤ B η α) → B (ν - target) (ν - target) ≤ B (ν - η) (ν - η)

theorem orthogonalCoordinateNorm_sub_comm {n : ℕ} (e : Basis (Fin n) ℝ V) (x y : V) :
    orthogonalCoordinateNorm e (x - y) = orthogonalCoordinateNorm e (y - x) := by
  simp only [orthogonalCoordinateNorm, map_sub, Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem coordinateForm_self_eq_norm {n : ℕ} (e : Basis (Fin n) ℝ V) (x : V) :
    orthogonalCoordinateForm e x x = orthogonalCoordinateNorm e x := by
  simp only [orthogonalCoordinateForm_apply, orthogonalCoordinateNorm, pow_two]

theorem bilinearRootProjection_of_scaled_coordinateForm {n : ℕ} (e : Basis (Fin n) ℝ V)
    (B : LinearMap.BilinForm ℝ V) (c : ℝ) (hc : 0 < c)
    (hB : B = c • orthogonalCoordinateForm e) (roots : Finset V) (ν target : V)
    (hproj : IsOrthogonalRootProjection e roots ν target) :
    IsBilinearRootProjection B roots ν target := by
  have hval (x y : V) : B x y = c * orthogonalWeightFunctional e (e.equivFun x) y := by
    rw [hB]
    rfl
  have hnorm (x : V) : B x x = c * orthogonalCoordinateNorm e x := by
    rw [hB]
    change c * orthogonalCoordinateForm e x x = _
    rw [coordinateForm_self_eq_norm]
  have hdom (x : V) : (∀ α ∈ roots, 0 ≤ B x α) ↔
      (∀ α ∈ roots, 0 ≤ orthogonalWeightFunctional e (e.equivFun x) α) := by
    constructor
    · intro h α hα
      have hx := h α hα
      rw [hval] at hx
      nlinarith
    · intro h α hα
      rw [hval]
      exact mul_nonneg hc.le (h α hα)
  constructor
  · exact (hdom target).mpr hproj.1
  · intro η hη
    rw [hnorm, hnorm, orthogonalCoordinateNorm_sub_comm e ν target,
      orthogonalCoordinateNorm_sub_comm e ν η]
    exact mul_le_mul_of_nonneg_left (hproj.2 η ((hdom η).mp hη)) hc.le

variable {ι N : Type*} [Finite ι] [AddCommGroup N] [Module ℝ N]

theorem typeB_positiveInvariantForm_exists_scalar {n : ℕ} (P : RootPairing ι ℝ V N)
    [P.IsRootSystem] (B : P.InvariantForm) (e : Basis (Fin n) ℝ V)
    (he : Set.range P.root = rootSetB e)
    (hpos : ∀ x : V, x ≠ 0 → 0 < B.form x x) :
    ∃ c : ℝ, 0 < c ∧ B.form = c • orthogonalCoordinateForm e := by
  cases n with
  | zero =>
    refine ⟨1, zero_lt_one, bilinearForm_eq_coordinateForm_of_basis B.form e 1 ?_⟩
    intro i
    exact Fin.elim0 i
  | succ n =>
    exact ⟨B.form (e 0) (e 0), hpos (e 0) (e.ne_zero 0),
      typeB_invariantForm_eq_coordinateForm P B e he 0⟩

theorem typeD_positiveInvariantForm_exists_scalar {n : ℕ} (hn : 3 ≤ n)
    (P : RootPairing ι ℝ V N) [P.IsRootSystem] (B : P.InvariantForm)
    (e : Basis (Fin n) ℝ V) (he : Set.range P.root = rootSetD e)
    (hpos : ∀ x : V, x ≠ 0 → 0 < B.form x x) :
    ∃ c : ℝ, 0 < c ∧ B.form = c • orthogonalCoordinateForm e := by
  let i₀ : Fin n := ⟨0, by omega⟩
  exact ⟨B.form (e i₀) (e i₀), hpos (e i₀) (e.ne_zero i₀),
    typeD_invariantForm_eq_coordinateForm hn P B e he i₀⟩

theorem typeB_rootProjection_of_invariantForm {n : ℕ} (P : RootPairing ι ℝ V N)
    [P.IsRootSystem] (B : P.InvariantForm) (e : Basis (Fin n) ℝ V)
    (he : Set.range P.root = rootSetB e)
    (hpos : ∀ x : V, x ≠ 0 → 0 < B.form x x) (ν target : V)
    (hproj : IsOrthogonalRootProjection e
      (orthogonalPositiveShortRoots e ∪ orthogonalPositiveLongRoots e) ν target) :
    IsBilinearRootProjection B.form
      (orthogonalPositiveShortRoots e ∪ orthogonalPositiveLongRoots e) ν target := by
  obtain ⟨c, hc, hB⟩ := typeB_positiveInvariantForm_exists_scalar P B e he hpos
  exact bilinearRootProjection_of_scaled_coordinateForm e B.form c hc hB _ ν target hproj

theorem typeD_rootProjection_of_invariantForm_of_rank_ge_three {n : ℕ} (hn : 3 ≤ n)
    (P : RootPairing ι ℝ V N) [P.IsRootSystem] (B : P.InvariantForm)
    (e : Basis (Fin n) ℝ V) (he : Set.range P.root = rootSetD e)
    (hpos : ∀ x : V, x ≠ 0 → 0 < B.form x x) (ν target : V)
    (hproj : IsOrthogonalRootProjection e (orthogonalPositiveLongRoots e) ν target) :
    IsBilinearRootProjection B.form (orthogonalPositiveLongRoots e) ν target := by
  obtain ⟨c, hc, hB⟩ := typeD_positiveInvariantForm_exists_scalar hn P B e he hpos
  exact bilinearRootProjection_of_scaled_coordinateForm e B.form c hc hB _ ν target hproj

def IsRootSystemProjection (P : RootPairing ι ℝ V N) (B : P.InvariantForm)
    (positive : ι → Prop) (ν target : V) : Prop :=
  (∀ α, positive α → 0 ≤ B.form target (P.root α)) ∧
    ∀ η, (∀ α, positive α → 0 ≤ B.form η (P.root α)) →
      B.form (ν - target) (ν - target) ≤ B.form (ν - η) (ν - η)

theorem rootSystemProjection_of_positive_root_finset (P : RootPairing ι ℝ V N)
    (B : P.InvariantForm) (positive : ι → Prop) (roots : Finset V)
    (hroots : ∀ v : V, v ∈ roots ↔ ∃ α, positive α ∧ P.root α = v)
    (ν target : V) (hproj : IsBilinearRootProjection B.form roots ν target) :
    IsRootSystemProjection P B positive ν target := by
  constructor
  · intro α hα
    exact hproj.1 (P.root α) ((hroots _).mpr ⟨α, hα, rfl⟩)
  · intro η hη
    apply hproj.2 η
    intro v hv
    obtain ⟨α, hα, rfl⟩ := (hroots v).mp hv
    exact hη α hα

end ClassicalFPP.SectionSix
