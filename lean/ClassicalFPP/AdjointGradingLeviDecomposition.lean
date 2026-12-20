import ClassicalFPP.AdjointGradingLeviProjection

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  (H : g) (hA : (⨆ z : ℂ, (LieAlgebra.ad ℂ g H).eigenspace z) = ⊤)
  (hreal : ∀ z : ℂ, ∀ x : g, x ≠ 0 → ⁅H, x⁆ = z • x → z.im = 0)

local notation "h" => adjointGradingAlgebra H
local notation "T" => adjointGradingGenerator H
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer H

include hA hreal in
/-- The positive root radical is the sum of the positive real adjoint eigenspaces. -/
theorem adjointGradingRadical_toSubmodule :
    (adjointGradingRadical H).toSubmodule =
      ⨆ r : ℝ, ⨆ (_ : 0 < r), (LieAlgebra.ad ℂ g H).eigenspace (r : ℂ) := by
  simpa only [adjointGradingRadical, positiveRootSubalgebra,
    LieSubmodule.iSup_toSubmodule, adjointGradingGenerator] using
    (semisimpleAdjoint_real_grading_eq (h) (T) hA hreal (fun r ↦ 0 < r)).symm

include hA hreal in
theorem adjointGradingRadical_le_nonnegative :
    adjointGradingRadical H ≤ nonnegativeAdjointSubalgebra H := by
  change (adjointGradingRadical H).toSubmodule ≤ _
  rw [adjointGradingRadical_toSubmodule H hA hreal]
  exact iSup_le fun r ↦ iSup_le fun hr ↦
    le_iSup_of_le ⟨r, le_of_lt hr⟩ le_rfl

include hA hreal in
/-- The existing root decomposition gives the actual zero and positive adjoint summands. -/
theorem adjointGradingLevi_exists_split (x : nonnegativeAdjointSubalgebra H) :
    ∃ (z : Z) (u : adjointGradingRadical H), x.val = z.val + u.val := by
  obtain ⟨z, u, he⟩ := nonnegativeRootSubalgebra_exists_split (h) (T)
    (adjointParabolicRootEquiv H hA hreal x)
  refine ⟨(adjointCentralizerRootEquiv H hA hreal).symm z, u, ?_⟩
  exact he

end ClassicalFPP
