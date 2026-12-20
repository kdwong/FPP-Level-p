import ClassicalFPP.SectionFourContentStagesLie
import ClassicalFPP.SectionFourOriginalGradedProjection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The direct sum of the outer and relative nilradicals for an odd monotone coarsening. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour
attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "𝔱" => originalNativeFullCartan n
local notation "W" => Module.Dual ℂ (originalNativeFullCartan n)

/-- The original positive nilradical is the sum of precisely the
strictly positive original root spaces; the zero weight contributes nothing. -/
theorem originalGradedRadical_root_space (c : Fin n → ℝ) :
    (originalGradedRadical n c).toSubmodule =
      ⨆ α : (𝔱).root, ⨆ (_ : 0 < (α.1 (originalNativeFullCartanParameter n c)).re),
        (rootSpace (𝔱) (α.1 : 𝔱 → ℂ)).toSubmodule := by
  change (⨆ χ : W, ⨆ (_ : 0 < (χ (originalNativeFullCartanParameter n c)).re),
    rootSpace (𝔱) (χ : 𝔱 → ℂ)).toSubmodule = _
  simp only [LieSubmodule.iSup_toSubmodule]
  apply le_antisymm
  · refine iSup_le fun χ ↦ iSup_le fun hχ ↦ ?_
    by_cases hz : χ = 0
    · subst χ; simp at hχ
    by_cases hR : rootSpace (𝔱) (χ : 𝔱 → ℂ) = ⊥
    · simp only [hR, LieSubmodule.bot_toSubmodule, bot_le]
    let w : Weight ℂ (𝔱) g := ⟨χ, hR⟩
    have hw : w.IsNonZero := fun he ↦ hz (DFunLike.coe_injective he)
    let α : (𝔱).root := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    exact le_iSup_of_le α (le_iSup_of_le hχ le_rfl)
  · exact iSup_le fun α ↦ iSup_le fun hα ↦
      le_iSup_of_le α.1.toLinear (le_iSup_of_le hα le_rfl)

variable (c : Fin n → ℝ) (F : ℝ → ℝ) (hmono : Monotone F)
  (hodd : ∀ x, F (-x) = -F x)

include hmono hodd in
/-- Strict positivity for the coarser grading implies strict positivity
for the original grading. -/
theorem contentTransform_root_positive_preimage (α : (𝔱).root)
    (hα : 0 < (α.1 (originalNativeFullCartanParameter n (F ∘ c))).re) :
    0 < (α.1 (originalNativeFullCartanParameter n c)).re := by
  obtain ⟨p, q, _, he⟩ := originalNativeFull_root_real_coordinates n α
  rw [he, signedRealDiagonal_comp_odd F hodd, signedRealDiagonal_comp_odd F hodd] at hα
  rw [he]
  apply sub_pos.mpr
  by_contra! hn
  exact (not_lt_of_ge (sub_nonpos.mpr (hmono hn))) hα

include hmono hodd in
/-- The nilradical of the coarser parabolic is contained in the fine nilradical. -/
theorem originalGradedRadical_contentTransform_le :
    originalGradedRadical n (F ∘ c) ≤ originalGradedRadical n c := by
  change (originalGradedRadical n (F ∘ c)).toSubmodule ≤ (originalGradedRadical n c).toSubmodule
  rw [originalGradedRadical_root_space, originalGradedRadical_root_space]
  exact iSup_le fun α ↦ iSup_le fun hα ↦ le_iSup_of_le α
    (le_iSup_of_le (contentTransform_root_positive_preimage n c F hmono hodd α hα) le_rfl)

include hmono hodd in
/-- The fine nilradical is the vector-space sum of the outer nilradical
and its intersection with the actual outer Levi. -/
theorem originalGradedRadical_contentTransform_split :
    (originalGradedRadical n c).toSubmodule =
      (originalGradedRadical n (F ∘ c)).toSubmodule ⊔
        ((originalGradedRadical n c).toSubmodule ⊓ (originalGradedLevi n (F ∘ c)).toSubmodule) := by
  apply le_antisymm
  · rw [originalGradedRadical_root_space n c]
    refine iSup_le fun α ↦ iSup_le fun hα ↦ ?_
    have hnonneg := contentTransform_root_nonnegative n F hmono hodd c α hα.le
    by_cases hz : (α.1 (originalNativeFullCartanParameter n (F ∘ c))).re = 0
    · apply le_sup_of_le_right
      refine le_inf ?_ ?_
      · exact le_iSup_of_le α (le_iSup_of_le hα le_rfl)
      · rw [originalGradedLevi_root_space]
        exact le_sup_of_le_right (le_iSup_of_le α (le_iSup_of_le hz le_rfl))
    · apply le_sup_of_le_left
      rw [originalGradedRadical_root_space]
      exact le_iSup_of_le α (le_iSup_of_le (lt_of_le_of_ne hnonneg (Ne.symm hz)) le_rfl)
  · exact sup_le (originalGradedRadical_contentTransform_le n c F hmono hodd) inf_le_left

/-- The two summands in the fine nilradical decomposition have zero intersection. -/
theorem originalGradedRadical_contentTransform_disjoint :
    Disjoint (originalGradedRadical n (F ∘ c)).toSubmodule
      ((originalGradedRadical n c).toSubmodule ⊓ (originalGradedLevi n (F ∘ c)).toSubmodule) := by
  have hd := (originalGradedLevi_isCompl_nonzero n (F ∘ c)).disjoint.symm.mono_left
    (originalGradedRadical_le_nonzero n (F ∘ c))
  exact hd.mono_right inf_le_right

end ClassicalFPP.SectionFour
