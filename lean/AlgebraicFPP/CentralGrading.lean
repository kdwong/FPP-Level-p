import AlgebraicFPP.InductionInStages
import ClassicalFPP.RootGradedLeviRootSpaces

/-! A grading vanishing on every root admits no proper coarsening. -/
noncomputable section

open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP

/-- If all roots have nonnegative real degree, the parabolic is the
whole Lie algebra. In particular this holds for the zero grading. -/
theorem nonnegativeRootSubalgebra_eq_top {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [IsKilling ℂ L] (C : LieSubalgebra ℂ L)
    [C.IsCartanSubalgebra] (H : C) (h : ∀ α : C.root, 0 ≤ (α.1 H).re) :
    nonnegativeRootSubalgebra C H = ⊤ := by
  apply top_unique
  change (⊤ : Submodule ℂ L) ≤ (nonnegativeRootSubalgebra C H).toSubmodule
  apply le_trans (b := (nonnegativeRootSubalgebra C 0).toSubmodule)
  · have he := congrArg LieSubmodule.toSubmodule (LieModule.iSup_genWeightSpace_eq_top' ℂ C L)
    simp only [LieSubmodule.top_toSubmodule] at he
    rw [← he, LieSubmodule.iSup_toSubmodule]
    change _ ≤ (⨆ χ : Module.Dual ℂ C, ⨆ (_ : 0 ≤ (χ 0).re),
      rootSpace C (χ : C → ℂ)).toSubmodule
    simp only [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ ↦ le_iSup_of_le χ ?_
    exact le_iSup_of_le (by simp : 0 ≤ (χ 0).re) le_rfl
  · rw [nonnegativeRootSubalgebra_root_space, nonnegativeRootSubalgebra_root_space]
    exact sup_le_sup le_rfl (iSup_mono fun α ↦ iSup_le fun _ ↦ le_iSup_of_le (h α) le_rfl)

namespace ABPTV
open RationalComodule

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  {P : CartanPair A₀ g₀} (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀))
  (X : HC.{0} (ambient P ha))

theorem OuterStages.of_central (C : PositiveCartan (ℂ ⊗[ℝ] g₀))
    (H₀ : C.h) (ψ : Module.Dual ℂ C.h) (hz : ∀ α : C.h.root, (α.1 H₀).re = 0) :
    OuterStages ha X C H₀ ψ := by
  intro H _ _ h hp
  exact (hp (nonnegativeRootSubalgebra_eq_top C.h H fun α ↦ h α (hz α).ge)).elim

end ABPTV
end ClassicalFPP
