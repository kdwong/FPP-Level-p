import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneGradingBlocks
import ClassicalFPP.MatrixResolutionSpectrum
import ClassicalFPP.SignedMatrixGrading
import AlgebraicFPP.PlaneCentralizer

/-! Inclusion of the positive radicals under coarsening of a real grading. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 480000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven.SignedOrder OrdinaryInduction
variable {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq J]
    {R : MatrixResolution ι J} {d c : ι → ℝ} {X Y : Matrix J J ℂ}

namespace MatrixResolution.Grading

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]
    {L : g →ₗ⁅ℂ⁆ Matrix J J ℂ} {H Z : g}

theorem positive_le (hX : R.Grading (L H) d) (hY : R.Grading (L Z) c)
    (hl : Function.Injective L) (he : ∀ i j, c i < c j → d i < d j) :
    positiveAdjointSpace Z ≤ positiveAdjointSpace H := by
  intro T hT
  have hm := hX.mem_sum hl T (fun t ↦ 0 < t) fun i j hn ↦
    hY.positive_entry hT (le_of_not_gt (fun e ↦ hn (sub_pos.mpr (he j i e))))
  change T ∈ ⨆ z : ℂ, ⨆ (_ : 0 < z.re), (ad ℂ g H).eigenspace z
  exact (show (⨆ t : {x : ℝ // 0 < x}, (ad ℂ g H).eigenspace (t.val:ℂ)) ≤
    ⨆ z : ℂ, ⨆ (_ : 0 < z.re), (ad ℂ g H).eigenspace z from
      iSup_le fun t ↦ le_iSup_of_le (t.val:ℂ) (le_iSup_of_le t.property le_rfl)) hm

#print axioms positive_le
end MatrixResolution.Grading
end ClassicalFPP
