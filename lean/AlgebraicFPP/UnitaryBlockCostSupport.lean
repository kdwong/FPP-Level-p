import AlgebraicFPP.UnitaryMinimumCost

/-! An equality of compact norms fixes the sums of the weights on each block. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace ClassicalFPP
namespace UnitaryBlockDatum
variable {n m p q : ℕ}

theorem strictly_increasing_perturbation (b : Fin n → ℝ) (hb : StrictMono b)
    (u : Fin n → ℝ) : ∃ c : ℝ, StrictMono (fun i ↦ c * b i + u i) := by
  let r (z : Fin n × Fin n) := (u z.1 - u z.2) / (b z.2 - b z.1)
  obtain ⟨t,ht⟩ := (Set.finite_range r).bddAbove
  refine ⟨t+1,?_⟩
  intro i j hij
  have hr : (u i - u j) / (b j - b i) < t + 1 :=
    lt_of_le_of_lt (ht (Set.mem_range_self (i,j))) (lt_add_one t)
  have he := (div_lt_iff₀ (sub_pos.mpr (hb hij))).mp hr
  dsimp only
  linarith only [he]

variable (d : UnitaryBlockDatum p q)

theorem rowEvaluation_perturb (μ : UnitaryWeight p q) (c : ℝ) (b u : Fin d.length → ℝ) :
    d.rowEvaluation μ (fun k ↦ c * b k + u k) =
      c * d.rowEvaluation μ b + d.rowEvaluation μ u := by
  have hm (x y z : ℝ) : x * (c * y + z) = c * (x * y) + x * z := by ring
  simp only [rowEvaluation,hm,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem rowEvaluation_neg (μ : UnitaryWeight p q) (u : Fin d.length → ℝ) :
    d.rowEvaluation μ (-u) = -d.rowEvaluation μ u := by
  simp only [rowEvaluation,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  ring

/-- At the minimum, equality holds in every central direction,
including those that do not define the parabolic. -/
theorem rowEvaluation_of_minimum (hd : d.IsValid) (μ : UnitaryWeight p q)
    (hμ : μ.IsDominantIntegral)
    (he : ∀ b, StrictMono b → d.rowEvaluation d.lowestWeight b ≤ d.rowEvaluation μ b)
    (hcost : μ.cost ≤ d.lowestWeight.cost) :
    ∀ u, d.rowEvaluation d.lowestWeight u = d.rowEvaluation μ u := by
  have hc : d.rowEvaluation d.lowestWeight d.costGrade = d.rowEvaluation μ d.costGrade := by
    linarith only [hcost,he _ (d.costGrade_strict hd),d.cost_support hd μ hμ]
  have hu (u) : d.rowEvaluation d.lowestWeight u ≤ d.rowEvaluation μ u := by
    obtain ⟨c,hc'⟩ := strictly_increasing_perturbation _ (d.costGrade_strict hd) u
    have h := he _ hc'
    rw [rowEvaluation_perturb,rowEvaluation_perturb,hc] at h
    exact le_of_add_le_add_left h
  intro u
  have hv := hu (-u)
  rw [rowEvaluation_neg,rowEvaluation_neg,neg_le_neg_iff] at hv
  exact le_antisymm (hu u) hv

end UnitaryBlockDatum

end ClassicalFPP
