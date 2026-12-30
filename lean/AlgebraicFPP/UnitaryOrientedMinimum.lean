import AlgebraicFPP.UnitaryBlockCostSupport
import AlgebraicFPP.UnitaryMinimumRows

/-! The minimum of the compact norm forces the same orientation in the two rows. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {n m p q : ℕ}

private theorem row_trace (b : Fin n → Fin m) (k : Fin m)
    (x : Fin n → ℝ) (v : ℝ) (hx : ∀ i, b i = k → x i = v) :
    (∑ i, x i * (if b i = k then 1 else 0)) =
      ((Finset.univ.filter (fun i ↦ b i = k)).card : ℝ) * v := by
  simp only [mul_ite,mul_one,mul_zero,← Finset.sum_filter]
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi ↦ hx i (Finset.mem_filter.mp hi).2

variable (d : UnitaryBlockDatum p q)

theorem block_evaluation (hd : d.IsValid) (μ : UnitaryWeight p q)
    (k : Fin d.length) (a b : Fin d.length → ℝ)
    (ha : ∀ i, μ.top i = a (d.topBlock i)) (hb : ∀ j, μ.bottom j = b (d.bottomBlock j)) :
    d.rowEvaluation μ (fun j ↦ if j = k then 1 else 0) =
      ((d.block k).topSize : ℝ) * a k + ((d.block k).bottomSize : ℝ) * b k := by
  unfold rowEvaluation
  rw [row_trace d.topBlock k μ.top (a k) (fun i hi ↦ (ha i).trans (congrArg a hi)),
    row_trace d.bottomBlock k μ.bottom (b k) (fun j hj ↦ (hb j).trans (congrArg b hj)),
    hd.2.2.1 k,hd.2.2.2.1 k]

/-- A dominant integral weight at the minimum in the chamber of the
block induction can differ from the prescribed lowest weight only by
reversing a collection of parallelograms. -/
theorem oriented_of_minimum (hd : d.IsValid) (μ : UnitaryWeight p q)
    (hμ : μ.IsDominantIntegral)
    (he : ∀ b, StrictMono b → d.rowEvaluation d.lowestWeight b ≤ d.rowEvaluation μ b)
    (hcost : μ.cost ≤ d.lowestWeight.cost) :
    ∃ s : Fin d.length → Bool, μ = (d.orient s).lowestWeight := by
  have hu := d.rowEvaluation_of_minimum hd μ hμ he hcost
  obtain ⟨s,t,ht,hb⟩ := d.minimum_rows hd μ hμ (hu _) hcost
  refine ⟨s,congrArg₂ UnitaryWeight.mk (funext ht) (funext ?_)⟩
  intro j
  let k := d.bottomBlock j
  have hp : 0 < (d.block k).bottomSize := by
    rw [← hd.2.2.2.1 k]
    exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have h := hu (fun l ↦ if l = k then 1 else 0)
  rw [d.block_evaluation hd d.lowestWeight k d.topRowValue d.bottomRowValue
        (fun _ ↦ rfl) (fun _ ↦ rfl),
      d.block_evaluation hd μ k (d.orient s).topRowValue (d.orient t).bottomRowValue ht hb,
      ← d.orient_block_trace hd s k] at h
  have hn : ((d.block k).bottomSize : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  exact (hb j).trans (mul_left_cancel₀ hn (add_left_cancel h).symm)

end UnitaryBlockDatum

end ClassicalFPP
