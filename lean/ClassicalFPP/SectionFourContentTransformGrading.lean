import ClassicalFPP.SectionFourCoarseContentParabolic

/-! Odd monotone coarsenings of the original content grading. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

/-- The ternary grading retaining exactly the absolute contents at least a. -/
def thresholdContentValue (a x : ℝ) : ℝ :=
  if a ≤ x then 1 else if x ≤ -a then -1 else 0

theorem thresholdContentValue_monotone {a : ℝ} (ha : 0 < a) :
    Monotone (thresholdContentValue a) := by
  intro x y hxy
  unfold thresholdContentValue
  split_ifs <;> linarith

theorem thresholdContentValue_odd {a : ℝ} (ha : 0 < a) (x : ℝ) :
    thresholdContentValue a (-x) = -thresholdContentValue a x := by
  unfold thresholdContentValue
  split_ifs <;> norm_num <;> linarith

theorem thresholdContentValue_zero {a : ℝ} (ha : 0 < a) :
    thresholdContentValue a 0 = 0 := by
  simp [thresholdContentValue, not_le.mpr ha, show ¬(0 : ℝ) ≤ -a by linarith]

/-- Oddness gives the same transformation on both signed diagonal axes. -/
theorem signedRealDiagonal_comp_odd {I : Type*} (F : ℝ → ℝ)
    (hodd : ∀ x, F (-x) = -F x) (c : I → ℝ) (p : I ⊕ I) :
    signedRealDiagonal (F ∘ c) p = F (signedRealDiagonal c p) := by
  cases p with
  | inl i => rfl
  | inr i => exact (hodd (c i)).symm

attribute [local instance] LieRing.ofAssociativeRing
variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- An odd monotone transformation preserves every nonnegative original root. -/
theorem contentTransform_root_nonnegative (F : ℝ → ℝ) (hmono : Monotone F)
    (hodd : ∀ x, F (-x) = -F x) (c : Fin n → ℝ)
    (α : (originalNativeFullCartan n).root)
    (hα : 0 ≤ (α.1 (originalNativeFullCartanParameter n c)).re) :
    0 ≤ (α.1 (originalNativeFullCartanParameter n (F ∘ c))).re := by
  obtain ⟨p, q, _, he⟩ := originalNativeFull_root_real_coordinates n α
  rw [he] at hα ⊢
  rw [signedRealDiagonal_comp_odd F hodd, signedRealDiagonal_comp_odd F hodd]
  exact sub_nonneg.mpr (hmono (sub_nonneg.mp hα))

/-- Every such coarsening is adapted to the original lowest-weight positive system. -/
theorem originalContentTransform_adapted (μ : Fin n → ℤ) (hμ : Antitone μ)
    (F : ℝ → ℝ) (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
    (α : (originalNativeFullCartan n).root)
    (hα : (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α) :
    0 ≤ (α.1 (originalNativeFullCartanParameter n (F ∘ signedContent μ))).re :=
  contentTransform_root_nonnegative n F hmono hodd (signedContent μ) α
    (originalContentGrading_adapted n μ hμ α hα)

/-- The original fine content parabolic lies in every odd monotone coarsening. -/
theorem originalGradedParabolic_le_contentTransform (F : ℝ → ℝ) (hmono : Monotone F)
    (hodd : ∀ x, F (-x) = -F x) (c : Fin n → ℝ) :
    originalGradedParabolic n c ≤ originalGradedParabolic n (F ∘ c) := by
  change (originalGradedParabolic n c).toSubmodule ≤
    (originalGradedParabolic n (F ∘ c)).toSubmodule
  rw [originalGradedParabolic_root_space, originalGradedParabolic_root_space]
  refine sup_le le_sup_left (iSup_le fun α ↦ iSup_le fun hα ↦ ?_)
  exact le_sup_of_le_right (le_iSup_of_le α
    (le_iSup_of_le (contentTransform_root_nonnegative n F hmono hodd c α hα) le_rfl))

end ClassicalFPP.SectionFour
