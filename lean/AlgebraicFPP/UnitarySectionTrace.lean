import AlgebraicFPP.UnitarySectionSquare
import AlgebraicFPP.InvariantTracePower
import Mathlib.LinearAlgebra.Trace

/-! Even power traces on the paired directions. -/
noncomputable section
open Matrix LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitarySection
open ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {s : I → Bool}
local notation "M" => Matrix I I ℂ

/-- Defining action on columns. -/
def columns (I : Type) [Fintype I] [DecidableEq I] :
    Matrix I I ℂ →ₗ⁅ℂ⁆ Module.End ℂ (I → ℂ) where
  toLinearMap := Matrix.toLinAlgEquiv'.toLinearMap
  map_lie' := by
    intro X Y
    change Matrix.toLinAlgEquiv' ⁅X,Y⁆ =
      ⁅Matrix.toLinAlgEquiv' X,Matrix.toLinAlgEquiv' Y⁆
    rw [Ring.lie_def,Ring.lie_def,map_sub,map_mul,map_mul]

namespace Frame
variable (T : Frame s J)

theorem trace_even (m : ℕ) (x : J → ℂ) :
    LinearMap.trace ℂ (I → ℂ) ((columns I (T.sectionMap x)) ^ (2 * (m+1))) =
      2 * ∑ i, (x i ^ 2) ^ (m+1) := by
  change LinearMap.trace ℂ (I → ℂ)
    ((Matrix.toLinAlgEquiv' (T.sectionMap x)) ^ (2 * (m+1))) = _
  rw [← map_pow,pow_mul,T.section_square,T.pairedDiagonal_pow]
  change LinearMap.trace ℂ (I → ℂ)
    (Matrix.toLin' (T.pairedDiagonal ((fun i ↦ x i ^ 2) ^ (m+1)))) = _
  rw [Matrix.trace_toLin'_eq,T.pairedDiagonal_trace]
  rfl

/-- The even power sums are restrictions of invariant functions. The
constant term includes only the matched coordinates. -/
theorem even_power_mem (m : ℕ) :
    (fun x : J → ℂ ↦ ∑ i, (x i ^ 2) ^ m) ∈ Algebra.adjoin ℂ
      (restrictedInvariants T.sectionMap : Set ((J → ℂ) → ℂ)) := by
  let A := Algebra.adjoin ℂ (restrictedInvariants T.sectionMap : Set ((J → ℂ) → ℂ))
  cases m with
  | zero =>
    rw [show (fun x : J → ℂ ↦ ∑ i, (x i ^ 2) ^ 0) =
        algebraMap ℂ ((J → ℂ) → ℂ) (Fintype.card J : ℂ) from by
      funext x
      change _ = (Fintype.card J : ℂ)
      simp]
    exact A.algebraMap_mem _
  | succ m =>
    have ht := trace_power_mem T.sectionMap (columns I) (2 * (m+1))
    have he : (2 : ℂ)⁻¹ • (fun x ↦ LinearMap.trace ℂ (I → ℂ)
        ((columns I (T.sectionMap x)) ^ (2 * (m+1)))) =
        fun x : J → ℂ ↦ ∑ i, (x i ^ 2) ^ (m+1) := by
      funext x
      rw [Pi.smul_apply,smul_eq_mul,T.trace_even,inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]
    exact he ▸ A.smul_mem (Algebra.subset_adjoin ht) (2 : ℂ)⁻¹

end Frame
end UnitarySection

end ClassicalFPP
