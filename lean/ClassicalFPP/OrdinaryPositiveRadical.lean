import ClassicalFPP.ConjugateCartanGrading
import ClassicalFPP.OrdinaryGradedDecomposition

/-! Identification of the ordinary radical by its adjoint spectrum. -/
noncomputable section
open LieAlgebra
namespace ClassicalFPP
set_option autoImplicit false

/-- For a real semisimple grading, selecting all weights with positive
real part gives the positive root radical. -/
theorem adjointGradingRadical_eq_positiveAdjointSpace
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    (H : g) (hA : (⨆ z : ℂ, (ad ℂ g H).eigenspace z) = ⊤)
    (hr : ∀ z : ℂ, ∀ X : g, X ≠ 0 → ⁅H,X⁆ = z • X → z.im = 0) :
    (adjointGradingRadical H).toSubmodule = positiveAdjointSpace H := by
  rw [adjointGradingRadical_toSubmodule H hA hr,positiveAdjointSpace]
  apply le_antisymm
  · exact iSup_le fun r ↦ iSup_le fun h ↦
      le_iSup_of_le (r:ℂ) (le_iSup_of_le (show 0 < (r:ℂ).re from h) le_rfl)
  refine iSup_le fun z ↦ iSup_le fun hz X hx ↦ ?_
  by_cases he : X = 0
  · rw [he]
    exact zero_mem _
  have hi := hr z X he (Module.End.mem_eigenspace_iff.mp hx)
  apply Submodule.mem_iSup_of_mem z.re
  apply Submodule.mem_iSup_of_mem hz
  rwa [show (z.re:ℂ) = z from Complex.ext rfl hi.symm]

end ClassicalFPP
