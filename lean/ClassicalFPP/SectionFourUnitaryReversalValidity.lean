import ClassicalFPP.SectionFourUnitaryReversalSites
import ClassicalFPP.SectionFourExplicitLocalReversal
import Mathlib.Order.Fin.Basic

/-! Reversal preserves validity of the unitary block datum, including
dominance and integrality of the prescribed compact rows. -/

noncomputable section
open scoped Classical BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private def orderedSkewSum {N : ℕ} (a : Fin N → ℝ) (k : Fin N) : ℝ :=
  (∑ j : Fin N, if j < k then a j else 0) -
    ∑ j : Fin N, if k < j then a j else 0

private theorem orderedSkewSum_sub {N : ℕ} (a : Fin N → ℝ)
    (l k : Fin N) (h : l < k) :
    orderedSkewSum a k - orderedSkewSum a l =
      a l + a k + 2 * ∑ j : Fin N, if l < j ∧ j < k then a j else 0 := by
  have hp (j : Fin N) :
      (if j < k then a j else 0) - (if k < j then a j else 0) -
        ((if j < l then a j else 0) - (if l < j then a j else 0)) =
      (if j = l then a j else 0) + (if j = k then a j else 0) +
        2 * (if l < j ∧ j < k then a j else 0) := by
    split_ifs <;> first | omega | ring
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ ↦ hp j)
  simpa only [orderedSkewSum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true] using hs

private def orderedRow {L : ℕ} (c δ o : Fin L → ℝ) (k : Fin L) : ℝ :=
  c k + o k + orderedSkewSum δ k

private theorem orderedRow_gap {L : ℕ} (c δ o : Fin L → ℝ)
    (l k : Fin L) (h : l < k) :
    orderedRow c δ o k - orderedRow c δ o l =
      (c k - c l) + (δ k + o k) + (δ l - o l) +
        2 * ∑ j : Fin L, if l < j ∧ j < k then δ j else 0 := by
  have hs := orderedSkewSum_sub δ l k h
  dsimp only [orderedRow]
  linarith

private theorem adjacent_missing_block {N L : ℕ}
    (f : Fin (N + 1) → Fin L) (hf : Antitone f) (i : Fin N)
    (m : Fin L) (hm : f i.succ < m ∧ m < f i.castSucc) :
    (Finset.univ.filter (fun a ↦ f a = m)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have he := (Finset.mem_filter.mp ha).2
  by_cases hai : a ≤ i.castSucc
  · have h := hf hai
    rw [he] at h
    exact (not_le_of_gt hm.2) h
  · have hia : i.succ ≤ a := by
      change i.val + 1 ≤ a.val
      change ¬a.val ≤ i.val at hai
      omega
    have h := hf hia
    rw [he] at h
    exact (not_le_of_gt hm.1) h

private theorem orderedRow_antitone {N L : ℕ}
    (c δ o : Fin L → ℝ) (f : Fin N → Fin L) (size : Fin L → ℕ)
    (hc : StrictMono c) (hf : Antitone f)
    (hcard : ∀ k, (Finset.univ.filter (fun i ↦ f i = k)).card = size k)
    (hend : ∀ k, -(1 / 2 : ℝ) ≤ δ k + o k ∧ -(1 / 2 : ℝ) ≤ δ k - o k)
    (hzero : ∀ k, size k = 0 → 0 ≤ δ k)
    (hint : ∀ i, ∃ z : ℤ, orderedRow c δ o (f i) = z) :
    Antitone (fun i ↦ orderedRow c δ o (f i)) := by
  cases N with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ N =>
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    have hlk := hf i.castSucc_le_succ
    rcases hlk.eq_or_lt with he | hlk
    · rw [he]
    · have hs : 0 ≤ ∑ j : Fin L, if f i.succ < j ∧ j < f i.castSucc then δ j else 0 := by
        apply Finset.sum_nonneg
        intro j _
        split_ifs with hj
        · apply hzero j
          rw [← hcard j]
          exact adjacent_missing_block f hf i j hj
        · exact le_rfl
      have hg : -(1 : ℝ) < orderedRow c δ o (f i.castSucc) - orderedRow c δ o (f i.succ) := by
        rw [orderedRow_gap c δ o (f i.succ) (f i.castSucc) hlk]
        have hpos := hc hlk
        have hleft := (hend (f i.castSucc)).1
        have hright := (hend (f i.succ)).2
        linarith
      obtain ⟨a, ha⟩ := hint i.castSucc
      obtain ⟨b, hb⟩ := hint i.succ
      rw [ha, hb] at hg ⊢
      have hab : (-1 : ℤ) < a - b := by exact_mod_cast hg
      have hba : b ≤ a := by omega
      exact_mod_cast hba

private def blockRowSize (top : Bool) (b : UnitaryBlock) : ℕ :=
  if top then b.topSize else b.bottomSize

private def blockRowImbalance (top : Bool) (b : UnitaryBlock) : ℝ :=
  ((blockRowSize (!top) b : ℝ) - blockRowSize top b) / 2

private def blockRowOrientation (top : Bool) (b : UnitaryBlock) : ℝ :=
  if top then b.orientationOffset else -b.orientationOffset

private theorem blockRowImbalance_endpoints (b : UnitaryBlock) (hb : b.IsValid) (top : Bool) :
    -(1 / 2 : ℝ) ≤ blockRowImbalance top b + blockRowOrientation top b ∧
      -(1 / 2 : ℝ) ≤ blockRowImbalance top b - blockRowOrientation top b := by
  rcases hb with ⟨_, hshape, _, _⟩
  cases hs : b.shape <;> cases top <;>
    simp only [UnitaryBlock.IsValid, hs] at hshape <;>
    simp only [blockRowImbalance, blockRowSize, blockRowOrientation,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true,
      UnitaryBlock.orientationOffset, hs] <;>
    first
    | simp only [hshape, sub_self, zero_div]; norm_num
    | rcases hshape with h | h
      all_goals
        have hr : (b.topSize : ℝ) + 1 = b.bottomSize ∨ (b.bottomSize : ℝ) + 1 = b.topSize := by
          first | exact Or.inl (by exact_mod_cast h) | exact Or.inr (by exact_mod_cast h)
        rcases hr with hr | hr <;> constructor <;> linarith

private theorem orderedSkewSum_half_difference {L : ℕ}
    (a b : Fin L → ℝ) (k : Fin L) :
    orderedSkewSum (fun j ↦ (b j - a j) / 2) k =
      orderedSkewSum b k - orderedSkewSum (fun j ↦ a j + b j) k / 2 := by
  have hs (P : Fin L → Prop) [DecidablePred P] :
      (∑ j : Fin L, if P j then (b j - a j) / 2 else 0) =
        (∑ j : Fin L, if P j then b j else 0) -
          (∑ j : Fin L, if P j then a j + b j else 0) / 2 := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  dsimp only [orderedSkewSum]
  rw [hs (fun j ↦ j < k), hs (fun j ↦ k < j)]
  ring

private theorem unitaryDatum_lowest_row_formula {p q : ℕ}
    (d : UnitaryBlockDatum p q) (top : Bool) (k : Fin d.length) :
    orderedRow (fun j ↦ (d.block j).content)
      (fun j ↦ blockRowImbalance top (d.block j))
      (fun j ↦ blockRowOrientation top (d.block j)) k =
      (d.block k).content - d.rhoRadical k + blockRowOrientation top (d.block k) +
        d.noncompactShift top k := by
  cases top <;>
    simp only [orderedRow, blockRowImbalance, blockRowSize,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true]
  · rw [orderedSkewSum_half_difference]
    simp only [orderedSkewSum, UnitaryBlockDatum.rhoRadical, UnitaryBlockDatum.noncompactShift,
      Bool.false_eq_true, if_false]
    have hs (P : Fin d.length → Prop) [DecidablePred P] :
        (∑ j : Fin d.length, if P j then ((d.block j).bottomSize : ℝ) + (d.block j).topSize else 0) =
        ∑ j : Fin d.length, if P j then ((d.block j).topSize : ℝ) + (d.block j).bottomSize else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> ring
    rw [hs (fun j ↦ j < k), hs (fun j ↦ k < j)]
    ring
  · rw [orderedSkewSum_half_difference]
    simp only [orderedSkewSum, UnitaryBlockDatum.rhoRadical, UnitaryBlockDatum.noncompactShift, if_true]
    ring

/-- Shape validity, increasing contents, the compact block assignments,
and integral prescribed rows already imply row dominance. -/
theorem unitaryDatum_lowest_dominant_of_integral {p q : ℕ}
    (d : UnitaryBlockDatum p q)
    (hshape : ∀ k, (d.block k).IsValid)
    (hc : StrictMono (fun k ↦ (d.block k).content))
    (hcardTop : ∀ k, (Finset.univ.filter (fun i ↦ d.topBlock i = k)).card = (d.block k).topSize)
    (hcardBottom : ∀ k, (Finset.univ.filter (fun i ↦ d.bottomBlock i = k)).card = (d.block k).bottomSize)
    (hTop : Antitone d.topBlock) (hBottom : Antitone d.bottomBlock)
    (hiTop : ∀ i, ∃ z : ℤ, d.lowestWeight.top i = z)
    (hiBottom : ∀ i, ∃ z : ℤ, d.lowestWeight.bottom i = z) :
    d.lowestWeight.IsDominantIntegral := by
  have ht (i : Fin p) :
      orderedRow (fun j ↦ (d.block j).content)
        (fun j ↦ blockRowImbalance true (d.block j))
        (fun j ↦ blockRowOrientation true (d.block j)) (d.topBlock i) = d.lowestWeight.top i :=
    unitaryDatum_lowest_row_formula d true (d.topBlock i)
  have hb (i : Fin q) :
      orderedRow (fun j ↦ (d.block j).content)
        (fun j ↦ blockRowImbalance false (d.block j))
        (fun j ↦ blockRowOrientation false (d.block j)) (d.bottomBlock i) = d.lowestWeight.bottom i :=
    unitaryDatum_lowest_row_formula d false (d.bottomBlock i)
  refine ⟨?_, ?_, hiTop, hiBottom⟩
  · have h := orderedRow_antitone
      (fun j ↦ (d.block j).content) (fun j ↦ blockRowImbalance true (d.block j))
      (fun j ↦ blockRowOrientation true (d.block j)) d.topBlock
      (fun j ↦ (d.block j).topSize) hc hTop hcardTop
      (fun j ↦ blockRowImbalance_endpoints (d.block j) (hshape j) true)
      (fun j hj ↦ by simp only [blockRowImbalance, blockRowSize, Bool.not_true, if_true,
          Bool.false_eq_true, if_false, hj, Nat.cast_zero, sub_zero]; positivity)
      (fun i ↦ (ht i).symm ▸ hiTop i)
    simpa only [ht] using h
  · have h := orderedRow_antitone
      (fun j ↦ (d.block j).content) (fun j ↦ blockRowImbalance false (d.block j))
      (fun j ↦ blockRowOrientation false (d.block j)) d.bottomBlock
      (fun j ↦ (d.block j).bottomSize) hc hBottom hcardBottom
      (fun j ↦ blockRowImbalance_endpoints (d.block j) (hshape j) false)
      (fun j hj ↦ by simp only [blockRowImbalance, blockRowSize, Bool.not_false, if_true,
          Bool.false_eq_true, if_false, hj, Nat.cast_zero, sub_zero]; positivity)
      (fun i ↦ (hb i).symm ▸ hiBottom i)
    simpa only [hb] using h

/-- A valid block remains valid under orientation reversal. In
particular, exponent inequalities are unchanged. -/
theorem unitaryBlock_reversed_isValid (b : UnitaryBlock) (hb : b.IsValid) :
    b.reversed.IsValid := by
  cases hs : b.shape <;>
    simpa only [UnitaryBlock.IsValid, UnitaryBlock.reversed, hs] using hb

/-- Reversal preserves the integral character lattice of both compact rows. -/
theorem unitaryDatum_reversed_lowest_integral {p q : ℕ}
    (d : UnitaryBlockDatum p q) (k : Fin d.length) (hd : d.IsValid) :
    (∀ i, ∃ z : ℤ, (d.reversed k).lowestWeight.top i = z) ∧
      ∀ j, ∃ z : ℤ, (d.reversed k).lowestWeight.bottom j = z := by
  constructor
  · intro i
    obtain ⟨z, hz⟩ := hd.2.2.2.2.2.2.2.2.1 i
    refine ⟨z - if d.topBlock i = k then unitaryOrientationStep (d.block k) else 0, ?_⟩
    rw [unitaryDatum_reversed_lowest_top, hz]
    by_cases hi : d.topBlock i = k <;>
      simp only [hi, if_true, if_false, Int.cast_sub, Int.cast_zero, unitaryOrientationStep_cast]
  · intro j
    obtain ⟨z, hz⟩ := hd.2.2.2.2.2.2.2.2.2 j
    refine ⟨z + if d.bottomBlock j = k then unitaryOrientationStep (d.block k) else 0, ?_⟩
    rw [unitaryDatum_reversed_lowest_bottom, hz]
    by_cases hj : d.bottomBlock j = k <;>
      simp only [hj, if_true, if_false, Int.cast_add, Int.cast_zero, unitaryOrientationStep_cast]

/-- Reversal preserves all validity conditions of a unitary block
datum. No restriction on paired exponents is needed for this assertion. -/
theorem unitaryDatum_reversed_isValid {p q : ℕ}
    (d : UnitaryBlockDatum p q) (k : Fin d.length) (hd : d.IsValid) :
    (d.reversed k).IsValid := by
  have hs (j : Fin d.length) : ((d.reversed k).block j).IsValid := by
    change (if j = k then (d.block j).reversed else d.block j).IsValid
    split_ifs
    · exact unitaryBlock_reversed_isValid (d.block j) (hd.1 j)
    · exact hd.1 j
  have hc : StrictMono (fun j ↦ ((d.reversed k).block j).content) := by
    intro a b hab
    change ((d.reversed k).block a).content < ((d.reversed k).block b).content
    rw [unitaryDatum_reversed_content, unitaryDatum_reversed_content]
    exact hd.2.1 hab
  have ht (j : Fin d.length) :
      (Finset.univ.filter (fun i ↦ (d.reversed k).topBlock i = j)).card =
        ((d.reversed k).block j).topSize := by
    rw [unitaryDatum_reversed_topSize]
    change (Finset.univ.filter (fun i ↦ d.topBlock i = j)).card = (d.block j).topSize
    exact hd.2.2.1 j
  have hb (j : Fin d.length) :
      (Finset.univ.filter (fun i ↦ (d.reversed k).bottomBlock i = j)).card =
        ((d.reversed k).block j).bottomSize := by
    rw [unitaryDatum_reversed_bottomSize]
    change (Finset.univ.filter (fun i ↦ d.bottomBlock i = j)).card = (d.block j).bottomSize
    exact hd.2.2.2.1 j
  have hi := unitaryDatum_reversed_lowest_integral d k hd
  exact ⟨hs, hc, ht, hb, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
    unitaryDatum_lowest_dominant_of_integral (d.reversed k) hs hc ht hb
      hd.2.2.2.2.1 hd.2.2.2.2.2.1 hi.1 hi.2⟩

end ClassicalFPP.SectionFour
