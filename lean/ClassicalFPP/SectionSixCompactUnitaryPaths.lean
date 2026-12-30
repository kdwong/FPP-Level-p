import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnitaryMatrixLogarithm
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! Paths in the compact unitary matrix factors. -/

noncomputable section
open Matrix Topology Langlands.RealCoveringGroups
open scoped Classical Matrix.Norms.L2Operator
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem compact_unitary_joined_one (U : unitary (Matrix J J ℂ)) : Joined 1 U := by
  letI : NormedAlgebra ℚ (Matrix J J ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  obtain ⟨L, hL, hU⟩ := exists_skewHermitian_log_of_mem_unitary U.val U.property
  have hunit (t : ℝ) : NormedSpace.exp (t • L) ∈ unitary (Matrix J J ℂ) := by
    apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    rw [skewAdjoint.mem_iff]
    simp only [star_smul, star_trivial, hL, smul_neg]
  refine ⟨{
    toFun := fun t ↦ ⟨NormedSpace.exp ((t : ℝ) • L), hunit t⟩
    continuous_toFun := ?_
    source' := ?_
    target' := ?_ }⟩
  · apply IsInducing.subtypeVal.continuous_iff.mpr
    exact NormedSpace.exp_continuous.comp (continuous_subtype_val.smul continuous_const)
  · apply Subtype.ext
    change NormedSpace.exp ((0 : ℝ) • L) = 1
    rw [zero_smul, NormedSpace.exp_zero]
  · apply Subtype.ext
    change NormedSpace.exp ((1 : ℝ) • L) = U.val
    rw [one_smul, hU]

theorem pathConnectedSpace_compact_unitary : PathConnectedSpace (unitary (Matrix J J ℂ)) := by
  refine ⟨⟨1⟩, fun U V ↦ ?_⟩
  exact (compact_unitary_joined_one U).symm.trans (compact_unitary_joined_one V)

end ClassicalFPP.SectionSix
