import ClassicalFPP.SplitSymplecticEndActualCompact

/-! The compact intersection with the real isotropic-line parabolic. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups ClassicalFPP.SplitSymplecticEnd
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SplitSymplecticEnd

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "a₀" => (Sum.inl () : Unit ⊕ J)
local notation "e₀" => (Pi.single a₀ (1 : ℂ))
local notation "e₀R" => (Pi.single (Sum.inl a₀) (1 : ℝ))

theorem unitary_active_scalar_square
    (g : Matrix.unitaryGroup (Unit ⊕ J) ℂ) (a : ℝ)
    (h : g.val *ᵥ e₀ = (a : ℂ) • e₀) : a ^ 2 = 1 := by
  have hcol (i : Unit ⊕ J) : g.val i a₀ =
      (a : ℂ) * if i = a₀ then 1 else 0 := by
    have hi := congrFun h i
    simpa [Matrix.mulVec_single_one, Pi.single_apply, Pi.smul_apply, smul_eq_mul] using hi
  have hu : (g.val.conjTranspose * g.val) a₀ a₀ = 1 := by
    have he := congrArg (fun M : Matrix (Unit ⊕ J) (Unit ⊕ J) ℂ ↦ M a₀ a₀)
      g.property.1
    simpa [Matrix.star_eq_conjTranspose, Matrix.one_apply] using he
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hcol] at hu
  have hr : a * a = 1 := by exact_mod_cast hu
  simpa only [pow_two] using hr

theorem unitary_active_scalar_row
    (g : Matrix.unitaryGroup (Unit ⊕ J) ℂ) (a : ℝ)
    (h : g.val *ᵥ e₀ = (a : ℂ) • e₀) (j : J) :
    g.val a₀ (Sum.inr j) = 0 := by
  have hcol (i : Unit ⊕ J) : g.val i a₀ =
      (a : ℂ) * if i = a₀ then 1 else 0 := by
    have hi := congrFun h i
    simpa [Matrix.mulVec_single_one, Pi.single_apply, Pi.smul_apply, smul_eq_mul] using hi
  have ha : (a : ℂ) ≠ 0 := by
    have hsq := unitary_active_scalar_square g a h
    have haR : a ≠ 0 := by nlinarith
    exact_mod_cast haR
  have hzero : (g.val.conjTranspose * g.val) a₀ (Sum.inr j) = 0 := by
    have he := congrArg (fun M : Matrix (Unit ⊕ J) (Unit ⊕ J) ℂ ↦ M a₀ (Sum.inr j))
      g.property.1
    simpa [Matrix.star_eq_conjTranspose, Matrix.one_apply] using he
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hcol] at hzero
  rcases hzero with hz | hz
  · exact False.elim (ha (by exact_mod_cast hz))
  · exact hz

theorem unitary_active_scalar_block
    (g : Matrix.unitaryGroup (Unit ⊕ J) ℂ) (a : ℝ)
    (h : g.val *ᵥ e₀ = (a : ℂ) • e₀) :
    g.val = Matrix.fromBlocks (fun _ _ : Unit ↦ (a : ℂ)) 0 0 g.val.toBlocks₂₂ := by
  have hcol (i : Unit ⊕ J) : g.val i a₀ =
      (a : ℂ) * if i = a₀ then 1 else 0 := by
    have hi := congrFun h i
    simpa [Matrix.mulVec_single_one, Pi.single_apply, Pi.smul_apply, smul_eq_mul] using hi
  ext i j
  cases i with
  | inl u =>
      cases u
      cases j with
      | inl v =>
          cases v
          simpa [Matrix.fromBlocks, hcol] using hcol a₀
      | inr v =>
          simpa [Matrix.fromBlocks] using unitary_active_scalar_row g a h v
  | inr u =>
      cases j with
      | inl v =>
          cases v
          simpa [Matrix.fromBlocks] using hcol (Sum.inr u)
      | inr v =>
          rfl

theorem unitary_active_residual
    (g : Matrix.unitaryGroup (Unit ⊕ J) ℂ) (a : ℝ)
    (h : g.val *ᵥ e₀ = (a : ℂ) • e₀) :
    g.val.toBlocks₂₂ ∈ Matrix.unitaryGroup J ℂ := by
  have hcol (j : J) : g.val (Sum.inr j) a₀ = 0 := by
    have hi := congrFun h (Sum.inr j)
    simpa [Matrix.mulVec_single_one, Pi.single_apply, Pi.smul_apply] using hi
  constructor
  · ext j k
    have he := congrArg
      (fun M : Matrix (Unit ⊕ J) (Unit ⊕ J) ℂ ↦ M (Sum.inr j) (Sum.inr k))
      g.property.1
    simpa [Matrix.toBlocks₂₂, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      unitary_active_scalar_row g a h, hcol, Matrix.one_apply] using he
  · ext j k
    have he := congrArg
      (fun M : Matrix (Unit ⊕ J) (Unit ⊕ J) ℂ ↦ M (Sum.inr j) (Sum.inr k))
      g.property.2
    simpa [Matrix.toBlocks₂₂, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      unitary_active_scalar_row g a h, hcol, Matrix.one_apply] using he

theorem unitary_active_scalar_is_compactIntersection
    (g : Matrix.unitaryGroup (Unit ⊕ J) ℂ) (a : ℝ)
    (h : g.val *ᵥ e₀ = (a : ℂ) • e₀) :
    ∃ c : endCompactIntersectionProduct J,
      endCompactIntersectionInclusion c = g := by
  have hsq := unitary_active_scalar_square g a h
  let ε : unitary ℝ := ⟨a, by
    constructor <;> simpa only [star_trivial, pow_two] using hsq⟩
  let B : Matrix.unitaryGroup J ℂ :=
    ⟨g.val.toBlocks₂₂, unitary_active_residual g a h⟩
  refine ⟨(ε, B), ?_⟩
  apply Subtype.ext
  exact (unitary_active_scalar_block g a h).symm

theorem compactIntersection_active_complex_line (c : endCompactIntersectionProduct J) :
    (endCompactIntersectionInclusion c).val *ᵥ e₀ =
      ((c.1.val : ℝ) : ℂ) • e₀ := by
  rw [Matrix.mulVec_single_one]
  ext i
  cases i with
  | inl u =>
      cases u
      simp [endCompactIntersectionInclusion, Matrix.fromBlocks]
  | inr j =>
      simp [endCompactIntersectionInclusion, Matrix.fromBlocks]

theorem compactIntersection_range_eq_active_real_line :
    Set.range (endCompactIntersectionInclusion (J := J)) =
      {g : Matrix.unitaryGroup (Unit ⊕ J) ℂ |
        ∃ a : ℝ, g.val *ᵥ e₀ = (a : ℂ) • e₀} := by
  ext g
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c.1.val, compactIntersection_active_complex_line c⟩
  · rintro ⟨a, ha⟩
    obtain ⟨c, hc⟩ := unitary_active_scalar_is_compactIntersection g a ha
    exact ⟨c, hc⟩

theorem real_active_line_iff_complex
    (g : Matrix.unitaryGroup (Unit ⊕ J) ℂ) (a : ℝ) :
    complexMatrixRealification g.val *ᵥ e₀R = a • e₀R ↔
      g.val *ᵥ e₀ = (a : ℂ) • e₀ := by
  constructor
  · intro h
    rw [Matrix.mulVec_single_one] at h ⊢
    funext i
    apply Complex.ext
    · have hi := congrFun h (Sum.inl i)
      by_cases hi0 : i = a₀
      all_goals simpa [hi0, complexMatrixRealification, Matrix.col_apply,
        Matrix.fromBlocks, Pi.single_apply, Pi.smul_apply, smul_eq_mul] using hi
    · have hi := congrFun h (Sum.inr i)
      by_cases hi0 : i = a₀
      all_goals simpa [hi0, complexMatrixRealification, Matrix.col_apply,
        Matrix.fromBlocks, Pi.single_apply, Pi.smul_apply, smul_eq_mul] using hi
  · intro h
    rw [Matrix.mulVec_single_one] at h ⊢
    funext i
    cases i with
    | inl j =>
        have hj := congrFun h j
        have hr := congrArg Complex.re hj
        by_cases hj0 : j = a₀
        all_goals simpa [hj0, complexMatrixRealification, Matrix.col_apply,
          Matrix.fromBlocks, Pi.single_apply, Pi.smul_apply, smul_eq_mul] using hr
    | inr j =>
        have hj := congrFun h j
        have hi := congrArg Complex.im hj
        by_cases hj0 : j = a₀
        all_goals simpa [hj0, complexMatrixRealification, Matrix.col_apply,
          Matrix.fromBlocks, Pi.single_apply, Pi.smul_apply, smul_eq_mul] using hi

/-- The proposed compact product is exactly the stabilizer of the active
real isotropic line inside the realified unitary group. -/
theorem compactIntersection_range_eq_real_active_line :
    Set.range (endCompactIntersectionInclusion (J := J)) =
      {g : Matrix.unitaryGroup (Unit ⊕ J) ℂ |
        ∃ a : ℝ, complexMatrixRealification g.val *ᵥ e₀R = a • e₀R} := by
  rw [compactIntersection_range_eq_active_real_line]
  ext g
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (real_active_line_iff_complex g a).mpr ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (real_active_line_iff_complex g a).mp ha⟩

end ClassicalFPP.SplitSymplecticEnd
