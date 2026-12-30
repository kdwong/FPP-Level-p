import ClassicalFPP.SectionEightActivePairing

/-! Products and traces in the positive eigenspace of the two split axes. -/
noncomputable section
open Matrix
open scoped Classical Matrix
namespace ClassicalFPP.SectionEight.Active
open Areas
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "G" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ

namespace Frame
variable (F : Frame ι)

theorem project_twice (X : G) :
    (2:ℂ) • F.project X = F.columnsᵀ * X * F.columns := by
  rw [F.project_apply,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem axis_transpose : F.axisᵀ = F.axis := by
  rw [axis,fromBlocks_transpose,transpose_zero,transpose_neg,F.form_transpose,neg_neg]

theorem project_transpose (X : G) : F.project Xᵀ = (F.project X)ᵀ := by
  rw [F.project_apply,F.project_apply,transpose_smul,transpose_mul,transpose_mul,
    transpose_transpose,Matrix.mul_assoc]

theorem columns_project {X : G} (h : F.axis * X = X * F.axis) :
    F.columns * F.project X = X * F.columns := by
  apply smul_right_injective (Matrix (ι ⊕ ι) Four ℂ) (by norm_num : (2:ℂ) ≠ 0)
  change (2:ℂ) • (F.columns * F.project X) = (2:ℂ) • (X * F.columns)
  rw [← Matrix.mul_smul,F.project_twice,← Matrix.mul_assoc,← Matrix.mul_assoc,
    F.columns_projector,Matrix.add_mul,Matrix.add_mul,Matrix.mul_assoc F.axis F.axis X,h,← Matrix.mul_assoc F.axis X F.axis,h]
  simp only [Matrix.mul_assoc,F.axis_columns,two_smul]

theorem project_mul_right (X : G) {Y : G} (h : F.axis * Y = Y * F.axis) :
    F.project (X*Y) = F.project X * F.project Y := by
  conv_rhs => lhs; rw [F.project_apply]
  rw [F.project_apply,Matrix.smul_mul,Matrix.mul_assoc _ F.columns,F.columns_project h]
  simp only [Matrix.mul_assoc]

theorem project_mul_left {X : G} (h : F.axis * X = X * F.axis) (Y : G) :
    F.project (X*Y) = F.project X * F.project Y := by
  have ht := congrArg Matrix.transpose h.symm
  rw [transpose_mul,transpose_mul,F.axis_transpose] at ht
  apply Matrix.transpose_injective
  rw [← F.project_transpose,transpose_mul,F.project_mul_right _ ht,transpose_mul,
    F.project_transpose,F.project_transpose]

theorem project_commutator {X : G} (h : F.axis * X = X * F.axis) (Y : G) :
    F.project (X*Y-Y*X) = F.project X * F.project Y - F.project Y * F.project X := by
  rw [map_sub,F.project_mul_left h,F.project_mul_right _ h]

theorem trace_project_twice (X : G) :
    2 * (F.project X).trace = (F.axis * F.axis * X).trace + (F.axis * X).trace := by
  rw [← smul_eq_mul,← trace_smul,F.project_twice,trace_mul_comm,
    ← Matrix.mul_assoc,F.columns_projector,Matrix.add_mul,trace_add]

theorem trace_project {X : G} (hx : Skew X) :
    2 * (F.project X).trace = (F.axis * X).trace := by
  have h := trace_skew_triple_zero F.axis_skew hx F.axis_skew rfl
  rw [trace_mul_comm (F.axis * X),← Matrix.mul_assoc] at h
  rw [F.trace_project_twice,h,zero_add]

/-- If $X$ commutes with the sum of the split axes and is supported on
the two planes, the trace against $X$ can be computed on the positive
eigenspace. The second factor $Y$ is arbitrary in the orthogonal algebra. -/
theorem trace_project_product {X Y : G} (hx : Skew X) (hy : Skew Y)
    (hc : F.axis * X = X * F.axis) (hs : F.axis * F.axis * X = X) :
    2 * (F.project Y * F.project X).trace = (Y * X).trace := by
  rw [trace_mul_comm (F.project Y),← F.project_mul_left hc,F.trace_project_twice,
    ← Matrix.mul_assoc,hs,← Matrix.mul_assoc F.axis X Y]
  have hz := trace_skew_triple_zero F.axis_skew hy hx hc
  have he : (F.axis * X * Y).trace = (F.axis * Y * X).trace := by
    rw [hc,Matrix.mul_assoc X F.axis,trace_mul_comm X]
  rw [he,hz,add_zero,trace_mul_comm]

end Frame
end ClassicalFPP.SectionEight.Active
