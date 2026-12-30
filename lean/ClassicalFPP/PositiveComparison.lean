import ClassicalFPP.PositiveResolvent
import Mathlib.Topology.Order.Compact

/-! Comparison of two solutions at a common parameter. -/
noncomputable section
open Set Metric
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 1900
namespace ClassicalFPP.PositiveResolvent

variable {Y E : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : Y → Module.Dual ℝ E) (D : Module.End ℝ E) (d : ℝ)

/-- A solution which is nonpositive at one point must be a nonnegative
element of the kernel if the same equation admits a strictly positive
solution with positive right hand side. -/
theorem comparison (he : Continuous fun p : Y × E ↦ e p.1 p.2)
    (hm : Minimum e D) {w : E} (hw : ∀ y, 0 < e y w)
    {t c b : ℝ} (ht : 0 ≤ t) (hc : 0 < c) (hb : 0 ≤ b)
    {f g : E} (hf : ∀ y, 0 ≤ e y f) (hF : pencil D d t f = c • w)
    (hG : pencil D d t g = b • w) {q : Y} (hq : e q g ≤ 0) :
    b = 0 ∧ ∀ y, 0 ≤ e y g := by
  have hf' := strict_of_solution e D d hm hw ht hc hf hF
  have hcont (u : E) : Continuous fun y ↦ e y u :=
    he.comp (continuous_id.prodMk continuous_const)
  have hdiv : Continuous fun y ↦ e y g / e y f :=
    (hcont g).div (hcont f) fun y ↦ (hf' y).ne'
  obtain ⟨p,_,hmin⟩ := isCompact_univ.exists_isMinOn
    (show (univ : Set Y).Nonempty from ⟨q,mem_univ _⟩) hdiv.continuousOn
  let m := e p g / e p f
  have hm₀ : m ≤ 0 :=
    (hmin (mem_univ q)).trans (div_nonpos_of_nonpos_of_nonneg hq (hf q))
  have hpos (y : Y) : 0 ≤ e y (g - m • f) := by
    rw [map_sub,map_smul,smul_eq_mul,sub_nonneg]
    exact (le_div_iff₀ (hf' y)).mp (hmin (mem_univ y))
  have hz : e p (g - m • f) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,show m * e p f = e p g from div_mul_cancel₀ _ (hf' p).ne',sub_self]
  have hh := pencil_nonpos e D d hm ht hpos hz
  rw [map_sub,map_smul,hF,hG,smul_smul,← sub_smul,map_smul,smul_eq_mul] at hh
  have hl := nonpos_of_mul_nonpos_left hh (hw p)
  have hm' : 0 ≤ m := (nonneg_of_mul_nonneg_left
    (hb.trans (sub_nonpos.mp hl)) hc)
  have hmz := le_antisymm hm₀ hm'
  rw [hmz,zero_mul,sub_zero] at hl
  exact ⟨le_antisymm hl hb,fun y ↦ by simpa only [hmz,zero_smul,sub_zero] using hpos y⟩

end ClassicalFPP.PositiveResolvent
