import AlgebraicFPP.Symplectic.SiegelBlockSpectrum
import ClassicalFPP.UnitaryBlockCharacters

/-! The full signed infinitesimal character in an arbitrary ordering
of the split Cartan. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.UnitaryBlockDatum

variable {p q : ℕ} (d : UnitaryBlockDatum p q)

open SectionFive.SiegelBlocks

private theorem count_row (x : ℝ) {m : ℕ} (f : Fin m → ℝ) :
    (List.ofFn f).count x = ∑ i, if f i = x then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    by_cases h : f 0 = x
    · rw [h,List.count_cons_self,if_pos rfl,ih,add_comm]
    · rw [List.count_cons_of_ne h,if_neg h,zero_add,ih]

private theorem count_blocks (x : ℝ) {m : ℕ} (f : Fin m → UnitaryBlock) :
    ((List.ofFn f).flatMap UnitaryBlock.signedCoordinateList).count x =
      ∑ i, (f i).signedCoordinateList.count x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ,List.flatMap_cons,List.count_append,ih]

def splitCoordinate (i : d.SplitSlot) : ℝ := (d.block i.1).content + d.splitExponent i

theorem splitCoordinate_perm (hd : d.IsValid) (e : Fin (p + q) ≃ d.SplitSlot) :
    (List.ofFn (fun i ↦ d.splitCoordinate (e i))).Perm d.signedCoordinateList := by
  apply List.perm_iff_count.mpr
  intro x
  rw [count_row,signedCoordinateList,count_blocks]
  refine (e.sum_comp (fun j ↦ if d.splitCoordinate j = x then (1 : ℕ) else 0)).trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h := one_block d hd 0 (fun z ↦ if z.1 + z.2 = x then 1 else 0) k
  simp only [splitLabel,label,sub_zero,add_zero,← sub_eq_add_neg] at h
  unfold splitCoordinate
  rw [h]
  simp only [UnitaryBlock.signedCoordinateList,List.count_append,count_row,
    List.count_replicate,beq_iff_eq]
  have hs := row_sizes _ (hd.1 k)
  split_ifs <;> omega

end ClassicalFPP.UnitaryBlockDatum
