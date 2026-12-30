import ClassicalFPP.SectionEightResidual
import ClassicalFPP.SectionEightDominance

/-! Positions in the original weight and the scalar shift on the residual Levi. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight

variable {n d : ℕ} {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}
  {t : ℤ}

theorem Sites.ofWeight_strictAnti (hm : Antitone m) (hp : ∀ i j, m i % 2 = m j % 2) :
    StrictAnti (Sites.ofWeight m hm hp).val := by
  intro i j hij
  have := hm hij.le
  have : i.val < j.val := hij
  simp only [Sites.ofWeight]
  omega

namespace Retains
local notation "S" => Sites.ofWeight m hm hp

theorem index_strictMono (R : Retains S d t) : StrictMono R.index := by
  intro i j hij
  have hh : (S).val (R.index j) < (S).val (R.index i) := by
    rw [R.val_index,R.val_index,block,block]
    have : i.val < j.val := hij
    omega
  exact (Sites.ofWeight_strictAnti hm hp).lt_iff_gt.mp hh

theorem index_consecutive (R : Retains S (d+1) t) (i : Fin d) :
    (R.index i.succ).val = (R.index i.castSucc).val + 1 := by
  have hs := R.index_strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have h := hm hs.le
  have he := R.val_index i.succ
  have hf := R.val_index i.castSucc
  change (R.index i.castSucc).val < (R.index i.succ).val at hs
  change m (R.index i.succ) + 2 * (n : ℤ) - 2 - 4 * (R.index i.succ).val =
    block (d+1) t i.succ.val at he
  change m (R.index i.castSucc) + 2 * (n : ℤ) - 2 - 4 * (R.index i.castSucc).val =
    block (d+1) t i.castSucc.val at hf
  simp only [block, Fin.val_succ, Fin.val_castSucc] at he hf
  omega

theorem index_eq (R : Retains S (d+1) t) (i : Fin (d+1)) :
    (R.index i).val = (R.index 0).val + i.val := by
  induction i using Fin.induction with
  | zero => simp
  | succ i h =>
    rw [R.index_consecutive,h,Fin.val_castSucc,Fin.val_succ,add_assoc]

/-- The original entries on this interval are all $u-v+t/2$, where $u,v$
are the numbers of positive and negative exterior sites. The entries of
the original compact weight in this statement are doubled. -/
theorem positions (R : Retains S d t) (hd : 0 < d) :
    ∃ u v : ℕ, n = u + d + v ∧
      (∀ i, (R.index i).val = u + i.val ∧ m (R.index i) = 2 * ((u : ℤ) - v) + t) ∧
      (∀ k, k.val < u ↔ 2 * (d : ℤ) + 2 + t ≤ (S).val k) ∧
      ∀ k, u+d ≤ k.val ↔ (S).val k ≤ -2 * (d : ℤ) - 2 + t := by
  cases d with
  | zero => omega
  | succ d =>
    let u := (R.index 0).val
    have hlast : (R.index (Fin.last d)).val = u + d := R.index_eq _
    have hle : u + (d+1) ≤ n := by have := (R.index (Fin.last d)).isLt; omega
    have ha := R.val_index 0
    have hb := R.val_index (Fin.last d)
    simp only [block, Fin.val_zero, Fin.val_last] at ha hb
    refine ⟨u,n-(u+(d+1)),by omega,?_,?_,?_⟩
    · intro i
      have h : (R.index i).val = u + i.val := R.index_eq i
      have he := R.val_index i
      change m (R.index i) + 2 * (n : ℤ) - 2 - 4 * (R.index i).val =
        block (d+1) t i.val at he
      unfold block at he
      exact ⟨h,by omega⟩
    · intro k
      change k < R.index 0 ↔ _
      rw [← (Sites.ofWeight_strictAnti hm hp).lt_iff_gt]
      have h : k ≠ R.index 0 → (S).val k + 4 ≤ (S).val (R.index 0) ∨
          (S).val (R.index 0) + 4 ≤ (S).val k := fun h ↦ (S).spacing h
      by_cases he : k = R.index 0
      · rw [he]; omega
      have := h he
      omega
    intro k
    have he : u + (d+1) ≤ k.val ↔ R.index (Fin.last d) < k := by
      change _ ↔ (R.index (Fin.last d)).val < k.val
      omega
    rw [he, ← (Sites.ofWeight_strictAnti hm hp).lt_iff_gt]
    by_cases hk : k = R.index (Fin.last d)
    · rw [hk]; omega
    have := (S).spacing hk
    omega

end Retains
end ClassicalFPP.SectionEight
