import ClassicalFPP.SectionEightUnitaryRows
import ClassicalFPP.SectionFourUnitaryContentChain

/-! A nonempty positive fibre yields a fundamental chain, including components supported on a single row. -/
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
variable (B : UnitaryBlockDatum (contentLevelIndexSet S.unitaryGrade a).card
    (contentLevelIndexSet S.unitaryGrade (-a)).card) (s : ℝ)

variable (ht : ∀ i, S.content (contentLevelIndex S.unitaryGrade a i) = (B.block (B.topBlock i)).content - s)
  (hb : ∀ j, S.content (contentNegativeLevelIndex S.unitaryGrade a j) = (B.block (B.bottomBlock j)).content - s)

include ha ht hb in
theorem component_fundamental (hB : B.IsValid) (hne : ∃ i, |S.unitaryGrade i| = a) :
    B.IsFundamental := by
  let A := positiveContentValues S.signedContent
  have htop (i : Fin p₀) : |S.unitaryGrade ((top₀) i)| = a := by
    rw [contentLevelIndex_level S.unitaryGrade a i,abs_of_pos ha]
  have hbot (j : Fin q₀) : |S.unitaryGrade ((bot₀) j)| = a := by
    rw [contentNegativeLevelIndex_level S.unitaryGrade a j,abs_neg,abs_of_pos ha]
  have cover (i : Fin n) (hi : |S.unitaryGrade i| = a) :
      ∃ k, (B.block k).content - s = S.content i := by
    rcases (abs_eq ha.le).mp hi with hx|hx
    · obtain ⟨j,hj⟩ := (S.top_level a i).mpr hx
      exact ⟨B.topBlock j,(ht j).symm.trans (congrArg S.content hj)⟩
    obtain ⟨j,hj⟩ := (S.bottom_level a i).mpr hx
    exact ⟨B.bottomBlock j,(hb j).symm.trans (congrArg S.content hj)⟩
  have occurs (k : Fin B.length) :
      ∃ i, |S.unitaryGrade i| = a ∧ S.content i = (B.block k).content - s := by
    have hn := (hB.1 k).1
    rw [← hB.2.2.1,← hB.2.2.2.1] at hn
    rcases Nat.add_pos_iff_pos_or_pos.mp hn with h|h
    · obtain ⟨i,hi⟩ := Finset.card_pos.mp h
      exact ⟨_,htop i,by rw [ht,(Finset.mem_filter.mp hi).2]⟩
    obtain ⟨j,hj⟩ := Finset.card_pos.mp h
    exact ⟨_,hbot j,by rw [hb,(Finset.mem_filter.mp hj).2]⟩
  obtain ⟨i,hi⟩ := hne
  obtain ⟨k,_⟩ := cover i hi
  refine unitaryDatum_isFundamental_of_chain_fibre B hB (Nat.zero_le k.val |>.trans_lt k.isLt)
    A (fun x hx ↦ (Finset.mem_filter.mp hx).2) s a ?_ ?_ ?_
  · intro j
    obtain ⟨u,hu,he⟩ := occurs j
    have hn := (S.unitaryGrade_ne_zero u).mp (abs_pos.mp (ha.trans_eq hu.symm))
    rw [← he,← S.abs_signed]
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩,abs_pos.mpr hn⟩
  · intro j
    obtain ⟨u,hu,he⟩ := occurs j
    rw [← he]
    exact (S.grade_abs u).symm.trans hu
  intro x hx hgrade
  obtain ⟨u,_,hu⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
  rw [S.abs_signed] at hu
  subst x
  exact cover u ((S.grade_abs u).trans hgrade)

end Sites

end ClassicalFPP.SectionEight
