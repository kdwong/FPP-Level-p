import ClassicalFPP.SectionSevenRealExterior

/-! Evenness and Clifford norm after restriction of scalars. -/

noncomputable section
open Module CliffordAlgebra Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
  ClassicalFPP.SectionSix
open scoped Classical MatrixGroups
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven

open Matrix

variable (n : ℕ)
local notation "C" => CliffordAlgebra (spinPolarizationForm n)
local notation "Q" => splitForm n

theorem splitForm_nondegenerate : (splitForm n).Nondegenerate := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticForm.radical_weightedSumSquares]
  apply bot_unique
  intro x hx
  rw [Submodule.mem_bot]
  funext i
  apply Pi.mem_spanSubset_iff.mp hx i
  cases i <;> simp [splitSigns]

theorem split_reverse (a : CliffordAlgebra (Q)) :
    CliffordAlgebra.reverse (splitEmbedding n a) =
      splitEmbedding n (CliffordAlgebra.reverse a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap c =>
    rw [CliffordAlgebra.reverse.commutes, AlgHom.commutes]
    change CliffordAlgebra.reverse (algebraMap ℂ (C) (c : ℂ)) = algebraMap ℂ (C) (c : ℂ)
    exact CliffordAlgebra.reverse.commutes _
  | ι x =>
    obtain ⟨v,w,rfl⟩ := isotropic_full x
    rw [CliffordAlgebra.reverse_ι, splitEmbedding_ι, CliffordAlgebra.reverse_ι]
  | mul a b ha hb => simp only [map_mul, CliffordAlgebra.reverse.map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem split_involute (a : CliffordAlgebra (Q)) :
    CliffordAlgebra.involute (splitEmbedding n a) =
      splitEmbedding n (CliffordAlgebra.involute a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap c =>
    rw [CliffordAlgebra.involute.commutes, AlgHom.commutes]
    exact CliffordAlgebra.involute.commutes (c : ℂ)
  | ι x =>
    obtain ⟨v,w,rfl⟩ := isotropic_full x
    rw [CliffordAlgebra.involute_ι, map_neg, splitEmbedding_ι, CliffordAlgebra.involute_ι]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem realExterior_norm (A : GLPos (Fin n) ℝ) :
    CliffordAlgebra.reverse (realExterior n A) * realExterior n A = 1 := by
  apply splitEmbedding_injective n
  rw [map_mul, ← split_reverse, realExterior_embedding, map_one, exteriorLift_norm]

theorem realExterior_even (A : GLPos (Fin n) ℝ) :
    realExterior n A ∈ CliffordAlgebra.even (Q) := by
  have he : CliffordAlgebra.involute (realExterior n A) = realExterior n A := by
    apply splitEmbedding_injective n
    rw [← split_involute, realExterior_embedding]
    exact CliffordAlgebra.involute_eq_of_mem_even (exteriorLift_even n A)
  have h : realExterior n A ∈ CliffordAlgebra.evenOdd (Q) 0 ⊔ CliffordAlgebra.evenOdd (Q) 1 := by
    rw [(CliffordAlgebra.evenOdd_isCompl (Q)).sup_eq_top]
    trivial
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp h
  rw [← e, map_add, CliffordAlgebra.involute_eq_of_mem_even ha,
    CliffordAlgebra.involute_eq_of_mem_odd hb] at he
  have hzero : (2 : ℝ) • b = 0 := by
    rw [two_smul]
    exact (congrArg (fun t ↦ t + b) (add_left_cancel he).symm).trans (neg_add_cancel _)
  have hb0 : b = 0 := (smul_eq_zero.mp hzero).resolve_left (by norm_num)
  rw [← e, hb0, add_zero]
  exact ha

end ClassicalFPP.SectionSeven
