import AlgebraicFPP.DiagonalResolution
import ClassicalFPP.OrdinaryGradedDecomposition

/-! The neutral and positive parts of a real diagonal adjoint grading. -/
noncomputable section
open LieAlgebra Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP
namespace MatrixResolution
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I g : Type} [Fintype I] [DecidableEq I] [LieRing g] [LieAlgebra ℂ g]
variable {L : g →ₗ⁅ℂ⁆ Matrix I I ℂ} (hi : Function.Injective L)
  {H : g} {r : I → ℝ} (hh : L H = diagonal fun i ↦ (r i : ℂ))
include hi hh

theorem centralizer_entries (X : g) :
    X ∈ OrdinaryInduction.SRV.elementCentralizer H ↔
      ∀ i j, r i ≠ r j → L X i j = 0 := by
  change ⁅H,X⁆ = 0 ↔ _
  constructor
  · intro he i j h
    apply (coordinateAxes_block _ i j).mp
    apply (coordinateAxes_grading hh).eigen_block (c := 0)
    · rw [← L.map_lie,he,map_zero,Complex.ofReal_zero,zero_smul]
    exact sub_ne_zero.mpr h
  intro he
  apply hi
  rw [L.map_lie,map_zero,hh,Ring.lie_def,sub_eq_zero]
  apply Matrix.ext
  intro i j
  rw [diagonal_mul,mul_diagonal]
  by_cases h : r i = r j
  · rw [h,mul_comm]
  rw [he i j h,mul_zero,zero_mul]

variable [FiniteDimensional ℂ g]

theorem radical_entries (X : g) :
    X ∈ adjointGradingRadical H ↔ ∀ i j, ¬ r j < r i → L X i j = 0 := by
  have h := coordinateAxes_grading hh
  have eq : (adjointGradingRadical H).toSubmodule =
      ⨆ c : {t : ℝ // 0 < t}, (ad ℂ g H).eigenspace (c.val : ℂ) := by
    rw [iSup_subtype]
    exact adjointGradingRadical_toSubmodule H (h.span hi) (h.real hi)
  change X ∈ (adjointGradingRadical H).toSubmodule ↔ _
  rw [eq]
  constructor
  · intro hx
    induction hx using Submodule.iSup_induction' with
    | zero =>
      intro i j _
      rw [map_zero,Matrix.zero_apply]
    | add x y _ _ hx hy =>
      intro i j hij
      rw [map_add,Matrix.add_apply,hx i j hij,hy i j hij,add_zero]
    | mem c x hx =>
      have he : ⁅H,x⁆ = (c.val : ℂ) • x := Module.End.mem_eigenspace_iff.mp hx
      have hf := congrArg L he
      rw [LieHom.map_lie,map_smul] at hf
      intro i j hij
      apply (coordinateAxes_block _ i j).mp
      exact h.eigen_block hf i j (ne_of_lt ((sub_nonpos.mpr (le_of_not_gt hij)).trans_lt c.property))
  intro hx
  apply h.mem_sum hi X (fun t ↦ 0 < t)
  exact fun i j hij ↦ (coordinateAxes_block _ i j).mpr
    (hx i j (fun he ↦ hij (sub_pos.mpr he)))

end MatrixResolution

end ClassicalFPP
