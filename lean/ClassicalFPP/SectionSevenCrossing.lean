import ClassicalFPP.SectionSevenReflection
import ClassicalFPP.SectionSevenZero

/-! The exceptional gap. If all centres are at least h, a negative
endpoint can survive the two boundary tests only in a block meeting
the odd half-spin string strictly below its upper end. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix ClassicalFPP.UnitaryBlockDatum
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace ClassicalFPP.SectionSeven

variable {a b : ℕ} {α : Weight a} {β : Weight b} {v : FullIndex a b 0 1 → ℝ}
  {h : ℝ}

namespace Chain

variable (T : Chain α β 0 1 v)

abbrev Obstructed (C : Cut α β) : Prop :=
  (T.rows.boundary (by decide) (by decide) C.even C.odd T.valid).OnlyBlocked T.F T.H

theorem gap (E : Exceptional (contents α β 0 1) v h) : T.d.AvoidsGap (T.s - h) (T.s + h) := by
  refine ⟨by linarith [E.short], fun y hy ↦ ?_⟩
  obtain ⟨i, hi⟩ := T.spectrum y hy
  have hl := E.lower i
  rw [hi] at hl
  rcases le_abs.mp hl with hu | hu
  · exact Or.inr (by linarith)
  exact Or.inl (by linarith)

theorem even_free (C : Cut α β) (k : Fin T.d.length) : ¬ T.rows.blocked true k := by
  rintro ⟨i, _, hi⟩
  exact (C.lower _).not_gt (Nat.lt_one_iff.mpr (hi.half C.even C.odd (by decide)))

variable {C : Cut α β} (E : Exceptional (contents α β 0 1) v h)
  (bad : T.Obstructed C) {k : Fin T.d.length}
  (high : ∀ t, T.s + h ≤ (T.d.block t).content)
  (hit : T.d.dual.Reaches k.rev (-(T.s - h)))

include E bad high hit in
theorem no_odd_increase : ¬ T.d.dual.LowerAt k.rev .plus := by
  intro lower
  obtain ⟨_, i, j, _, _, _, neg⟩ := reflected_crossing T.unitary T.valid T.fundamental
    T.normalized (T.gap E) high hit (u := true) lower
  exact T.even_free C _ (bad .minus i.rev j.rev neg)

include E bad high hit in
/-- An equality of the contragredient row on its maximal interval
prevents an exterior odd entry from meeting a terminal half. -/
theorem crossing_odd (j : Fin T.q) (hj : T.d.bottomBlock j = k) :
    β (T.rows.bottom j) = 0 ∧ ¬ RaiseFree β (T.rows.bottom j) := by
  have no := T.no_odd_increase E bad high hit
  refine ⟨?_, fun free ↦ no (hj ▸ T.rows.dual_lower free)⟩
  obtain ⟨u, lower⟩ := T.d.dual.some_lower (T.d.dual_valid T.valid) (paired_of_reaches hit)
  cases u
  · exact (no lower).elim
  obtain ⟨b', i, z, kb, flat, endRow, neg⟩ := reflected_crossing T.unitary T.valid
    T.fundamental T.normalized (T.gap E) high hit (u := false) lower
  obtain ⟨l, hl, obs⟩ := bad .plus i.rev z.rev neg
  have hb : (T.d.bottomBlock l).rev = b' := by rw [hl]; exact endRow
  have he := flat b' kb le_rfl
  rw [← hb, ← hj, Position.dual_bottom, Position.dual_bottom, neg_inj] at he
  exact (T.rows.bottom_equal C.odd he.symm).trans (obs.half C.odd C.even (by decide))

theorem bottom_present {k : Fin T.d.length} (hp : 0 < (T.d.block k).bottomSize) :
    ∃ j, T.d.bottomBlock j = k := by
  rw [← T.valid.2.2.2.1] at hp
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hp
  exact ⟨j, (Finset.mem_filter.mp hj).2⟩

theorem top_present {k : Fin T.d.length} (hp : 0 < (T.d.block k).topSize) :
    ∃ i, T.d.topBlock i = k := by
  rw [← T.valid.2.2.1] at hp
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hp
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- All coordinates of a given positive content occur in the
corresponding block of the chain. -/
theorem bottom_lift {k : Fin T.d.length} (hp : 0 < (T.d.block k).bottomSize)
    (i : Fin b) (hi : spinContent β α 1 0 i = (T.d.block k).content - T.s) :
    ∃ j, T.d.bottomBlock j = k ∧ T.rows.bottom j = i := by
  obtain ⟨j, hj⟩ := T.bottom_present hp
  obtain ⟨l, rfl⟩ := T.rows.bottom_maximal j i (hi.symm ▸ sub_pos.mpr (T.rows.positive k))
    (by rw [T.rows.bottom_content, hj, hi]; norm_num)
  exact ⟨l, T.valid.2.1.injective (sub_left_inj.mp
    ((T.rows.bottom_content l).symm.trans hi)), rfl⟩

/-- A signed spectral coordinate is recorded together with its own
block, including the unmatched coordinate of a trapezoid. -/
def At {ε δ : ℕ} {v : FullIndex a b ε δ → ℝ} (T : Chain α β ε δ v)
    (i : FullIndex a b ε δ) (k : Fin T.d.length) : Prop :=
  contents α β ε δ i = (T.d.block k).content - T.s ∧
    ((∃ t, v i + T.s = (T.d.block k).content + (T.d.block k).exponent t ∨
           v i + T.s = (T.d.block k).content - (T.d.block k).exponent t) ∨
      ((T.d.block k).topSize ≠ (T.d.block k).bottomSize ∧ v i + T.s = (T.d.block k).content))

theorem At.contains {ε δ : ℕ} {v : FullIndex a b ε δ → ℝ}
    {T : Chain α β ε δ v} {i : FullIndex a b ε δ} {k : Fin T.d.length}
    (hi : T.At i k) : T.Contains i := ⟨⟨k, hi.1⟩, k, hi.2⟩

include E in
theorem negative {i : FullIndex a b 0 1} (hi : T.At i k) (hn : v i < 0) :
    Paired (T.d.block k) ∧ T.d.dual.Reaches k.rev (-(T.s - h)) := by
  have h₁ := E.lower i
  rw [abs_of_neg hn] at h₁
  have h₂ := T.rows.positive k
  rcases hi.2 with ⟨t, ht | ht⟩ | ⟨_, ht⟩
  · linarith [(T.valid.1 k).2.2.2 t]
  · have pair : Paired (T.d.block k) := lt_min_iff.mp (Nat.zero_lt_of_lt t.isLt)
    refine ⟨pair, ?_⟩
    change ∃ z, -(T.s - h) ≤ (T.d.dual.block k.rev).content + (T.d.block k.rev.rev).exponent z
    rw [T.d.dual_content k.rev, Fin.rev_rev]
    exact ⟨t, by linarith⟩
  linarith

end Chain
end ClassicalFPP.SectionSeven
