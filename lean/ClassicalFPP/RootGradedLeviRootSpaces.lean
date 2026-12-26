import ClassicalFPP.RootGradedLeviDecomposition
import Mathlib.Algebra.Lie.Weights.Killing

/-! Cartan and nonzero-root descriptions of the graded parabolic and Levi. -/

noncomputable section
set_option maxHeartbeats 500000

open LieAlgebra LieModule Langlands.RealCoveringGroups

namespace ClassicalFPP

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [FiniteDimensional ℂ L] [IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]

private theorem root_sum_eq_cartan_sup (p : Module.Dual ℂ H → Prop)
    (hp : p 0) :
    (⨆ χ : Module.Dual ℂ H,
      ⨆ (_ : p χ), (rootSpace H (χ : H → ℂ)).toSubmodule) =
      H.toSubmodule ⊔
        ⨆ α : H.root, ⨆ (_ : p α.1.toLinear),
          (rootSpace H (α.1 : H → ℂ)).toSubmodule := by
  have hzero : (rootSpace H (0 : H → ℂ)).toSubmodule = H.toSubmodule := by
    rw [rootSpace_zero_eq]
    rfl
  apply le_antisymm
  · refine iSup_le fun χ ↦ iSup_le fun hχ ↦ ?_
    by_cases hz : χ = 0
    · subst χ
      exact hzero.le.trans le_sup_left
    · by_cases hR : rootSpace H (χ : H → ℂ) = ⊥
      · simp only [hR, LieSubmodule.bot_toSubmodule, bot_le]
      · let w : Weight ℂ H L := ⟨χ, hR⟩
        have hw : w.IsNonZero := fun he ↦ hz (DFunLike.coe_injective he)
        let α : H.root := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
        exact le_sup_of_le_right (le_iSup_of_le α (le_iSup_of_le hχ le_rfl))
  · refine sup_le ?_ (iSup_le fun α ↦ iSup_le fun hα ↦ ?_)
    · rw [← hzero]
      exact le_iSup_of_le 0 (le_iSup_of_le hp le_rfl)
    · exact le_iSup_of_le α.1.toLinear (le_iSup_of_le hα le_rfl)

theorem nonnegativeRootSubalgebra_root_space (H₀ : H) :
    (nonnegativeRootSubalgebra H H₀).toSubmodule =
      H.toSubmodule ⊔
        ⨆ α : H.root, ⨆ (_ : 0 ≤ (α.1 H₀).re),
          (rootSpace H (α.1 : H → ℂ)).toSubmodule := by
  change (⨆ χ : Module.Dual ℂ H,
    ⨆ (_ : 0 ≤ (χ H₀).re), rootSpace H (χ : H → ℂ)).toSubmodule = _
  simp only [LieSubmodule.iSup_toSubmodule]
  exact root_sum_eq_cartan_sup H (fun χ ↦ 0 ≤ (χ H₀).re) (by simp)

theorem zeroRealRootSubalgebra_root_space (H₀ : H) :
    (zeroRealRootSubalgebra H H₀).toSubmodule =
      H.toSubmodule ⊔
        ⨆ α : H.root, ⨆ (_ : (α.1 H₀).re = 0),
          (rootSpace H (α.1 : H → ℂ)).toSubmodule := by
  rw [zeroRealRootSubalgebra_toSubmodule]
  exact root_sum_eq_cartan_sup H (fun χ ↦ (χ H₀).re = 0) (by simp)

theorem cartan_le_zeroRealRootSubalgebra (H₀ : H) :
    H ≤ zeroRealRootSubalgebra H H₀ := by
  change H.toSubmodule ≤ (zeroRealRootSubalgebra H H₀).toSubmodule
  rw [zeroRealRootSubalgebra_root_space]
  exact le_sup_left

end ClassicalFPP
