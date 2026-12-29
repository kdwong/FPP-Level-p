import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum

noncomputable section
open scoped Classical

namespace ClassicalFPP

/-- The positive half-sum minus its Weyl translate is the sum of the
positive roots whose inverse translates are negative. -/
theorem sub_weyl_positiveRootHalfSum
    {I M N : Type*} [Fintype I] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing I ℂ M N) (B : P.Base) (w : P.weylGroup) :
    let ρ := (1 / 2 : ℂ) • ∑ i ∈ Finset.univ.filter B.IsPos, P.root i
    ρ - w • ρ = ∑ i ∈ Finset.univ.filter
      (fun i ↦ B.IsPos i ∧ ¬ B.IsPos ((P.weylGroupToPerm w).symm i)), P.root i := by
  let _ := P.indexNeg
  let e := P.weylGroupToPerm w
  let f := w.val.weightEquiv P P
  let p := B.IsPos
  let q := fun i ↦ p (e.symm i)
  let a := fun i ↦ if p i then P.root i else 0
  let b := fun i ↦ if q i then P.root i else 0
  let u := fun i ↦ if p i ∧ ¬ q i then P.root i else 0
  let v := fun i ↦ if ¬ p i ∧ q i then P.root i else 0
  have hroot (i : I) : P.root (-i) = -P.root i := P.root_eq_neg_iff.mpr rfl
  have hswap (i : I) : e (-i) = -(e i) := by
    apply P.root.injective
    rw [← P.weylGroup_apply_root w (-i), hroot, hroot, ← P.weylGroup_apply_root w i]
    exact f.map_neg (P.root i)
  have hsymm (i : I) : e.symm (-i) = -(e.symm i) := by
    apply e.injective
    rw [e.apply_symm_apply, hswap, e.apply_symm_apply]
  have hq (i : I) : q (-i) ↔ ¬ q i := by
    change p (e.symm (-i)) ↔ ¬ p (e.symm i)
    rw [hsymm]
    exact RootPairing.Base.IsPos.neg_iff_not B (e.symm i)
  have htranslate : f (∑ i : I, a i) = ∑ i : I, b i := by
    rw [map_sum]
    apply Fintype.sum_equiv e
    intro i
    change f (if p i then P.root i else 0) =
      if p (e.symm (e i)) then P.root (e i) else 0
    rw [e.symm_apply_apply]
    by_cases hi : p i
    · rw [if_pos hi, if_pos hi]
      exact P.weylGroup_apply_root w i
    · simp only [if_neg hi, map_zero]
  have hdiff : (∑ i : I, a i) - (∑ i : I, b i) = (∑ i : I, u i) - ∑ i : I, v i := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hp : p i <;> by_cases hi : q i <;> simp [a, b, u, v, hp, hi]
  let n : Equiv.Perm I := Function.Involutive.toPerm (fun i ↦ -i) neg_neg
  have hsum : (∑ i : I, v i) = -∑ i : I, u i := by
    rw [← Fintype.sum_equiv n (fun i ↦ v (n i)) v (fun _ ↦ rfl), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (if ¬ p (-i) ∧ q (-i) then P.root (-i) else 0) =
      -(if p i ∧ ¬ q i then P.root i else 0)
    rw [show p (-i) ↔ ¬ p i from RootPairing.Base.IsPos.neg_iff_not B i, hq, hroot]
    by_cases hp : p i <;> by_cases hi : q i <;> simp [hp, hi]
  dsimp only
  simp only [Finset.sum_filter]
  change (1 / 2 : ℂ) • (∑ i : I, a i) - f ((1 / 2 : ℂ) • (∑ i : I, a i)) = ∑ i : I, u i
  rw [map_smul, ← smul_sub, htranslate, hdiff, hsum, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  norm_num

end ClassicalFPP
