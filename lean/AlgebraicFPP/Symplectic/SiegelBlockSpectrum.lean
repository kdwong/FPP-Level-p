import AlgebraicFPP.Symplectic.SiegelBlockCartan
import ClassicalFPP.UnitaryBlockInduction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev

/-! The split Cartan with multiplicities, in the ordering of the unitary blocks. -/

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ClassicalFPP.SectionFive

namespace SiegelBlocks

private theorem paired_sum (m n : ℕ) (h : n = m + m ∨ n = m + (m + 1))
    (f : Fin n → ℕ) (g k : Fin m → ℕ) (c : ℕ)
    (hg : ∀ i : Fin n, ∀ hi : i.val < m, f i = g ⟨i.val,hi⟩)
    (hk : ∀ i : Fin n, ∀ hi : n - 1 - i.val < m, f i = k ⟨n - 1 - i.val,hi⟩)
    (hc : ∀ i : Fin n, m ≤ i.val → m ≤ n - 1 - i.val → f i = c) :
    ∑ i, f i = (if n = m + m then 0 else c) + (∑ i, g i) + ∑ i, k i := by
  rcases h with rfl | rfl
  · rw [Fin.sum_univ_add,if_pos rfl,zero_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ hg _ i.isLt
    · refine (Finset.sum_congr rfl ?_).trans (Equiv.sum_comp Fin.revPerm k)
      intro i _
      rw [hk _ (by simp only [Fin.val_natAdd]; omega)]
      apply congrArg k
      apply Fin.ext
      simp only [Fin.val_natAdd,Fin.revPerm_apply,Fin.val_rev]
      omega
  · rw [Fin.sum_univ_add,if_neg (by omega),Fin.sum_univ_succ (n := m)
      (fun i ↦ f (Fin.natAdd m i))]
    have h₁ : (∑ i : Fin m, f (Fin.castAdd (m+1) i)) = ∑ i, g i :=
      Finset.sum_congr rfl fun i _ ↦ hg _ i.isLt
    have h₂ : (∑ i : Fin m, f (Fin.natAdd m i.succ)) = ∑ i, k i := by
      refine (Finset.sum_congr rfl ?_).trans (Equiv.sum_comp Fin.revPerm k)
      intro i _
      rw [hk _ (by simp only [Fin.val_natAdd,Fin.val_succ]; omega)]
      apply congrArg k
      apply Fin.ext
      simp only [Fin.val_natAdd,Fin.val_succ,Fin.revPerm_apply,Fin.val_rev]
      omega
    have h₀ : f (Fin.natAdd m (0 : Fin (m+1))) = c :=
      hc _ (by simp) (by simp only [Fin.val_natAdd,Fin.val_zero]; omega)
    rw [h₁,h₂,h₀]
    omega

variable {p q : ℕ} (d : UnitaryBlockDatum p q) (hd : d.IsValid) (t : ℝ)

def splitLabel (i : d.SplitSlot) := (label d t i.1, d.splitExponent i)

include hd in
theorem one_block (F : ℝ × ℝ → ℕ) (k : Fin d.length) :
    let b := d.block k
    let x := label d t k
    (∑ i : Fin (b.topSize + b.bottomSize), F (splitLabel d t ⟨k,i⟩)) =
      ((if b.bottomSize < b.topSize then F (x,0) else 0) +
       (if b.topSize < b.bottomSize then F (x,0) else 0)) +
      (∑ i, F (x,b.exponent i)) + ∑ i, F (x,-b.exponent i) := by
  dsimp only
  have hs := row_sizes _ (hd.1 k)
  refine (paired_sum (min (d.block k).topSize (d.block k).bottomSize)
    ((d.block k).topSize + (d.block k).bottomSize) (by omega)
    (fun i ↦ F (splitLabel d t ⟨k,i⟩)) (fun i ↦ F (label d t k,(d.block k).exponent i))
    (fun i ↦ F (label d t k,-(d.block k).exponent i)) (F (label d t k,0))
    ?_ ?_ ?_).trans ?_
  · intro i hi
    simp only [splitLabel,UnitaryBlockDatum.splitExponent,dif_pos hi]
  · intro i hi
    have hi' : ¬ i.val < min (d.block k).topSize (d.block k).bottomSize := by omega
    simp only [splitLabel,UnitaryBlockDatum.splitExponent,dif_neg hi',dif_pos hi]
  · intro i hi hj
    simp only [splitLabel,UnitaryBlockDatum.splitExponent,dif_neg (not_lt.mpr hi),
      dif_neg (not_lt.mpr hj)]
  · split_ifs <;> omega

/-- The paired labels and the unmatched labels account for every
coordinate of the maximally split Cartan, with its full multiplicity. -/
theorem spectrum : (cartan d hd t).cartan = Finset.univ.val.map (splitLabel d t) := by
  apply Multiset.ext.mpr
  intro z
  unfold CartanData.cartan
  simp only [cartan,Multiset.map_add,Multiset.map_map,Multiset.count_add,count_map,
    Finset.sum_filter,Fintype.sum_sigma,Function.comp_apply,pair,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ (one_block d hd t
    (fun y ↦ if z = y then 1 else 0) k).symm

end SiegelBlocks
end ClassicalFPP.SectionFive
