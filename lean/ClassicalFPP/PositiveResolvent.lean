import SharedGK.Modules.Basic
import Mathlib.Topology.Compactness.Compact

/-! The minimum principle for a finite-dimensional resolvent. -/
noncomputable section
open Set Metric
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 1900
namespace ClassicalFPP.PositiveResolvent

variable {Y E : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : Y → Module.Dual ℝ E) (D : Module.End ℝ E) (d : ℝ)

/-- A linear operator satisfying the positive minimum principle for the
specified family of evaluations. -/
def Minimum : Prop :=
  ∀ f : E, (∀ y, 0 ≤ e y f) → ∀ y, e y f = 0 → 0 ≤ e y (D f)

/-- The affine segment from the identity to the operator at the
comparison eigenvalue. -/
def pencil (t : ℝ) : Module.End ℝ E :=
  (1 - t + t*d) • LinearMap.id - t • D

theorem pencil_apply (t : ℝ) (f : E) :
    pencil D d t f = (1 - t + t*d) • f - t • D f := rfl

theorem pencil_nonpos (hm : Minimum e D) {t : ℝ} (ht : 0 ≤ t)
    {f : E} (hf : ∀ y, 0 ≤ e y f) {y : Y} (hy : e y f = 0) :
    e y (pencil D d t f) ≤ 0 := by
  rw [pencil_apply,map_sub,map_smul,map_smul,hy,smul_zero,zero_sub,smul_eq_mul]
  exact neg_nonpos.mpr (mul_nonneg ht (hm f hf y hy))

theorem strict_of_solution (hm : Minimum e D) {w : E} (hw : ∀ y, 0 < e y w)
    {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) {f : E} (hf : ∀ y, 0 ≤ e y f)
    (he : pencil D d t f = c • w) : ∀ y, 0 < e y f := by
  intro y
  refine (hf y).lt_of_ne fun hy ↦ ?_
  have h := pencil_nonpos e D d hm ht hf hy.symm
  rw [he,map_smul,smul_eq_mul] at h
  exact (mul_pos hc (hw y)).not_ge h

end ClassicalFPP.PositiveResolvent
