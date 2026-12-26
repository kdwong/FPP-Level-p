import ClassicalFPP.SectionFourUnitaryBlockSites

/-! The strict smaller-content boundary at a paired unitary block. -/

noncomputable section
open ClassicalFPP.SectionFour
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionFive

private theorem lower_or_tie {n r : ℕ} (f : Fin n → Fin r) (u : Fin n → ℝ)
    (hf : Antitone f) (hu : Antitone u) (k : Fin r)
    (hk : 0 < (Finset.univ.filter fun i ↦ f i = k).card) :
    (∃ i, f i = k ∧ UnitaryWeight.LowerStrict u i) ∨
      ∃ i j, f i = k ∧ f j < k ∧ j.val = i.val + 1 ∧ u j = u i := by
  let A := Finset.univ.filter fun i ↦ f i = k
  have hA : A.Nonempty := Finset.card_pos.mp hk
  let i := A.max' hA
  have hi := (Finset.mem_filter.mp (A.max'_mem hA)).2
  by_cases h : UnitaryWeight.LowerStrict u i
  · exact Or.inl ⟨i, hi, h⟩
  unfold UnitaryWeight.LowerStrict at h
  push Not at h
  obtain ⟨l, hil, hl⟩ := h
  let j : Fin n := ⟨i.val + 1, by omega⟩
  have hij : i < j := Nat.lt_succ_self _
  refine Or.inr ⟨i, j, hi, lt_of_le_of_ne ((hf hij.le).trans_eq hi) ?_, rfl,
    le_antisymm (hu hij.le) (hl.trans (hu (show j ≤ l from hil)))⟩
  exact fun he ↦ hij.not_ge (A.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))

variable {p q : ℕ} (d : UnitaryBlockDatum p q) (hd : d.IsValid)
include hd

/-- A tie across blocks gives two sites at distance two. An intervening
nonempty block would make their distance strictly larger. -/
private theorem tied_predecessor {k l : Fin d.length} {x y : ℝ}
    (hx : x ∈ unitaryBlockSites (d.block k) ((d.block k).content + d.rhoRadical k))
    (hy : y ∈ unitaryBlockSites (d.block l) ((d.block l).content + d.rhoRadical l))
    (he : x = y + 2) (t : Fin d.length) (ht : t < k) : t ≤ l := by
  by_contra! hlt
  have hk := (unitaryBlockSites_bounds _ (hd.1 k) _ _ hx).1
  have hl := (unitaryBlockSites_bounds _ (hd.1 l) _ _ hy).2
  rw [unitaryDatum_rhoRadical_lowerSize d hd k] at hk
  rw [unitaryDatum_rhoRadical_lowerSize d hd l] at hl
  have hn : (1 : ℝ) ≤ (d.block t).topSize + (d.block t).bottomSize := by
    exact_mod_cast (show 1 ≤ (d.block t).topSize + (d.block t).bottomSize from (hd.1 t).1)
  have hc : (d.block l).content < (d.block k).content := hd.2.1 (hlt.trans ht)
  linarith [unitaryDatumLowerSize_step d l t hlt, unitaryDatumLowerSize_step d t k ht]

omit hd in
private theorem row_sum (i : Fin p) (j : Fin q) (h : d.topBlock i = d.bottomBlock j) :
    d.lowestWeight.top i + d.lowestWeight.bottom j = 2 * (d.block (d.topBlock i)).content := by
  have hs (k : Fin d.length) :
      d.noncompactShift true k + d.noncompactShift false k = 2 * d.rhoRadical k := by
    simp only [UnitaryBlockDatum.noncompactShift, UnitaryBlockDatum.rhoRadical, if_true,
      Bool.false_eq_true, if_false, show ∀ (P : Prop) [Decidable P] (a b : ℝ),
        (if P then a + b else 0) = (if P then a else 0) + (if P then b else 0) from
          by intros; split <;> simp, Finset.sum_add_distrib]
    ring
  simp only [UnitaryBlockDatum.lowestWeight, ← h]
  linarith [hs (d.topBlock i)]

/-- At least one lowered row is free at a reaching block. If both rows
were tied, their common predecessor would have the same content. -/
theorem paired_block_strict_direction (k : Fin d.length) {h : ℝ} (hr : d.Reaches k h) :
    ∃ ε : UnitaryDirection, match ε with
    | .plus => ∃ j, d.bottomBlock j = k ∧ UnitaryWeight.LowerStrict d.lowestWeight.bottom j
    | .minus => ∃ i, d.topBlock i = k ∧ UnitaryWeight.LowerStrict d.lowestWeight.top i := by
  obtain ⟨l, _⟩ := hr
  obtain ⟨hp, hq⟩ := lt_min_iff.mp (Nat.zero_lt_of_lt l.isLt)
  rcases lower_or_tie d.topBlock d.lowestWeight.top hd.2.2.2.2.1 hd.2.2.2.2.2.2.1 k
      (by rwa [hd.2.2.1]) with hu | ⟨i, i', hi, hi', hit, hti⟩
  · exact ⟨.minus, hu⟩
  rcases lower_or_tie d.bottomBlock d.lowestWeight.bottom hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 k
      (by rwa [hd.2.2.2.1]) with hu | ⟨j, j', hj, hj', hjt, htj⟩
  · exact ⟨.plus, hu⟩
  have he : d.topBlock i' = d.bottomBlock j' := by
    apply le_antisymm
    · apply tied_predecessor d hd (unitaryDatum_bottomSite_mem_block d hd j)
        (unitaryDatum_bottomSite_mem_block d hd j') _ _ (hj.symm ▸ hi')
      simp only [unitaryBottomSite, htj, hjt, Nat.cast_add, Nat.cast_one]
      ring
    · apply tied_predecessor d hd (unitaryDatum_topSite_mem_block d hd i)
        (unitaryDatum_topSite_mem_block d hd i') _ _ (hi.symm ▸ hj')
      simp only [unitaryTopSite, hti, hit, Nat.cast_add, Nat.cast_one]
      ring
  have hc : (d.block (d.topBlock i')).content < (d.block (d.topBlock i)).content :=
    hd.2.1 (hi.symm ▸ hi')
  linarith [row_sum d i j (hi.trans hj.symm), row_sum d i' j' he]

end ClassicalFPP.SectionFive
