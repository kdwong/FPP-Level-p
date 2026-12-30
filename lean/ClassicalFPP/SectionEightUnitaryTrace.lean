import ClassicalFPP.SectionEightUnitaryComplement
import ClassicalFPP.PairedGradeCount

/-! The trace of the nilradical on a positive component in terms of the earlier absolute grades. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 670000
namespace ClassicalFPP.SectionEight
open SectionFour
variable {n : ℕ} (S : Sites (Fin n)) (a : ℝ)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "top₀" => contentLevelIndex (Sites.unitaryGrade S) a
local notation "bot₀" => contentNegativeLevelIndex (Sites.unitaryGrade S) a
namespace Sites

variable (ha : 0 < a)

local notation "z₀" => Finset.card (contentLocalComplementSet (Sites.unitaryGrade S) a)
local notation "axes₀" => Equiv.symm (contentLocalProductAxes (Sites.unitaryGrade S) a ha)
local notation "r₀" => (fun i ↦ (Sites.radius S i : ℝ) / 2)

open SectionSix

theorem trace_split (f : ℝ → ℂ) :
    (∑ i, f |S.unitaryGrade i|) =
      ((p₀ : ℂ) + q₀) * f a +
        ∑ i : Fin z₀, f |S.unitaryGrade ((axes₀) (.inr i))| := by
  let e : (Fin p₀ ⊕ Fin q₀) ⊕ Fin z₀ ≃ Fin n :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin z₀))).trans (axes₀)
  rw [← Equiv.sum_comp e (fun i ↦ f |S.unitaryGrade i|),
    Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [e,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,
    Equiv.refl_apply,contentLocalProductAxes_top,contentLocalProductAxes_bottom,
    contentLevelIndex_level S.unitaryGrade a,contentNegativeLevelIndex_level S.unitaryGrade a,
    abs_neg,abs_of_pos ha,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,add_mul]

def componentTrace : ℝ := 2 * (S.earlierSites a ha : ℝ) + p₀ + q₀ - 1

theorem level_trace : levelTrace S.unitaryGrade a = (S.componentTrace a ha : ℂ) := by
  let f : ℝ → ℂ := fun x ↦ (if x < a then 2 else 0) + if x = a then 1 else 0
  have he : levelTrace S.unitaryGrade a = (∑ i, f |S.unitaryGrade i|) - 1 := by
    simp only [levelTrace,f,Finset.sum_add_distrib,← Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul,mul_one]
    ring
  have hf : f a = 1 := by simp [f]
  rw [he,S.trace_split a ha,hf]
  have hc (j : Fin z₀) : f |S.unitaryGrade ((axes₀) (.inr j))| =
      if |S.unitaryGrade ((axes₀) (.inr j))| < a then (2:ℂ) else 0 := by
    simp only [f,if_neg (contentLocalProductAxes_complement S.unitaryGrade a ha j),add_zero]
  simp only [hc,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,componentTrace,earlierSites]
  push_cast
  ring

end Sites

end ClassicalFPP.SectionEight
