import ClassicalFPP.SectionFourOuterBoundaryRows
import ClassicalFPP.SectionFourLocalReversalSites

/-! Both original row inequalities for an isolated inward parallelogram. -/

noncomputable section
open scoped Classical BigOperators
set_option maxHeartbeats 1200000

namespace ClassicalFPP.SectionFour

theorem contentLevelIndex_head_strict {n : ℕ} (c : Fin n → ℝ) (hc : Antitone c)
    (a : ℝ) (t : Fin (contentLevelIndexSet c a).card) (ht : t.val = 0) :
    ∀ x, x < contentLevelIndex c a t → a < c x := by
  intro x hx
  have hw : a ≤ c x := (contentLevelIndex_level c a t) ▸ hc hx.le
  by_contra hn
  have he : c x = a := le_antisymm (le_of_not_gt hn) hw
  let S := contentLevelIndexSet c a
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  let u := (S.orderIsoOfFin rfl).symm ⟨x, hxS⟩
  have hu : contentLevelIndex c a u = x :=
    congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hxS⟩)
  have hl := (contentLevelIndex c a).lt_iff_lt.mp (hu ▸ hx)
  have : u.val < t.val := hl
  omega

theorem contentLevelIndex_tail_strict {n : ℕ} (c : Fin n → ℝ) (hc : Antitone c)
    (a : ℝ) (t : Fin (contentLevelIndexSet c a).card)
    (ht : t.val + 1 = (contentLevelIndexSet c a).card) :
    ∀ x, contentLevelIndex c a t < x → c x < a := by
  intro x hx
  have hw : c x ≤ a := (contentLevelIndex_level c a t) ▸ hc hx.le
  by_contra hn
  have he : c x = a := le_antisymm hw (le_of_not_gt hn)
  let S := contentLevelIndexSet c a
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  let u := (S.orderIsoOfFin rfl).symm ⟨x, hxS⟩
  have hu : contentLevelIndex c a u = x :=
    congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hxS⟩)
  have hl := (contentLevelIndex c a).lt_iff_lt.mp (hu ▸ hx)
  have : t.val < u.val := hl
  have := u.isLt
  omega

theorem unitarySingleton_balanced_rows {p q : ℕ} (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hlen : d.length = 1) (k : Fin d.length)
    (hshape : (d.block k).shape = .rectangle ∨ (d.block k).shape = .parallelogramPlus ∨
      (d.block k).shape = .parallelogramMinus) :
    p = q ∧ ∀ i j, d.lowestWeight.top i - d.lowestWeight.bottom j =
      2 * (d.block k).orientationOffset := by
  have hu (u : Fin d.length) : u = k := by apply Fin.ext; have := u.isLt; have := k.isLt; omega
  have hlt (u v : Fin d.length) : ¬ u < v := by rw [hu u, hu v]; exact lt_irrefl _
  have hr (u : Fin d.length) : d.rhoRadical u = 0 := by
    simp [UnitaryBlockDatum.rhoRadical, hlt]
  have hn (b : Bool) (u : Fin d.length) : d.noncompactShift b u = 0 := by
    simp [UnitaryBlockDatum.noncompactShift, hlt]
  have hf₁ : (Finset.univ.filter fun i ↦ d.topBlock i = k) = Finset.univ :=
    Finset.filter_eq_self.mpr fun _ _ ↦ hu _
  have hf₂ : (Finset.univ.filter fun i ↦ d.bottomBlock i = k) = Finset.univ :=
    Finset.filter_eq_self.mpr fun _ _ ↦ hu _
  have hp : p = (d.block k).topSize := by simpa [hf₁] using hd.2.2.1 k
  have hq : q = (d.block k).bottomSize := by simpa [hf₂] using hd.2.2.2.1 k
  have hb : (d.block k).topSize = (d.block k).bottomSize := by
    rcases hshape with h | h | h <;> simpa [UnitaryBlock.IsValid, h] using (hd.1 k).2.1
  refine ⟨hp.trans (hb.trans hq.symm), ?_⟩
  intro i j
  simp only [UnitaryBlockDatum.lowestWeight, hr, hn, sub_zero, add_zero]
  rw [hu (d.topBlock i), hu (d.bottomBlock j)]
  ring

private theorem local_paired_step {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (a : ℝ) (ha : 0 < a)
    (hpq : (contentLevelIndexSet (signedContent μ) a).card =
      (contentLevelIndexSet (signedContent μ) (-a)).card)
    (i : Fin (contentLevelIndexSet (signedContent μ) a).card)
    (j : Fin (contentLevelIndexSet (signedContent μ) (-a)).card) (hij : i.val = j.val)
    (e : ℤ) (he : (contentLocalTwistedWeight (signedContent μ) a μ).top i -
      (contentLocalTwistedWeight (signedContent μ) a μ).bottom j = e) :
    site μ (contentLevelIndex (signedContent μ) a i) +
      site μ (contentNegativeLevelIndex (signedContent μ) a j) = e := by
  have ht := contentLocalTwistedWeight_top_site (signedContent μ) (signedContent_antitone μ hμ) a ha μ i
  have hb := contentLocalTwistedWeight_bottom_site (signedContent μ) (signedContent_antitone μ hμ) a ha μ j
  have hpqR : ((contentLevelIndexSet (signedContent μ) a).card : ℝ) =
      (contentLevelIndexSet (signedContent μ) (-a)).card := by exact_mod_cast hpq
  have hijR : (i.val : ℝ) = j.val := by exact_mod_cast hij
  dsimp only [unitaryTopSite, unitaryBottomSite] at ht hb
  have h : (site μ (contentLevelIndex (signedContent μ) a i) : ℝ) +
      site μ (contentNegativeLevelIndex (signedContent μ) a j) = (e : ℝ) := by linarith
  exact_mod_cast h

/-- For a positive isolated parallelogram, every strict inward witness has
both required strict lowering inequalities in the original compact row. -/
theorem rawParallelogram_plus_inward_rows {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (a : ℝ) (ha : 0 < a)
    (d : UnitaryBlockDatum (contentLevelIndexSet (signedContent μ) a).card
      (contentLevelIndexSet (signedContent μ) (-a)).card)
    (hd : d.IsValid) (hlen : d.length = 1) (k : Fin d.length)
    (hshape : (d.block k).shape = .parallelogramPlus)
    (hlocal : contentLocalTwistedWeight (signedContent μ) a μ = d.lowestWeight)
    (i : Fin (contentLevelIndexSet (signedContent μ) a).card)
    (j : Fin (contentLevelIndexSet (signedContent μ) (-a)).card)
    (hstrict : d.lowestWeight.DirectionalStrict .minus i j) :
    (∀ x, contentLevelIndex (signedContent μ) a i < x →
      μ x < μ (contentLevelIndex (signedContent μ) a i)) ∧
    (∀ x, contentNegativeLevelIndex (signedContent μ) a j < x →
      μ x < μ (contentNegativeLevelIndex (signedContent μ) a j)) := by
  obtain ⟨hpq, hdif⟩ := unitarySingleton_balanced_rows d hd hlen k (Or.inr (Or.inl hshape))
  have hrow (u v) : d.lowestWeight.top u - d.lowestWeight.bottom v = 1 := by
    simpa [UnitaryBlock.orientationOffset, hshape] using hdif u v
  have hi : i.val + 1 = (contentLevelIndexSet (signedContent μ) a).card := by
    by_contra hn
    let u : Fin (contentLevelIndexSet (signedContent μ) a).card := ⟨i.val + 1, by have := i.isLt; omega⟩
    have hs := hstrict.1 u (by change i.val < u.val; dsimp [u]; omega)
    have h₁ := hrow u j; have h₂ := hrow i j
    linarith
  have hj : j.val = 0 := by
    by_contra hn
    let v : Fin (contentLevelIndexSet (signedContent μ) (-a)).card := ⟨0, by have := j.isLt; omega⟩
    have hs := hstrict.2 v (by change v.val < j.val; dsimp [v]; omega)
    have h₁ := hrow i v; have h₂ := hrow i j
    linarith
  let ji : Fin (contentLevelIndexSet (signedContent μ) (-a)).card := ⟨i.val, by rw [← hpq]; exact i.isLt⟩
  let ij : Fin (contentLevelIndexSet (signedContent μ) a).card := ⟨j.val, by rw [hpq]; exact j.isLt⟩
  have hstep₁ := local_paired_step μ hμ a ha hpq i ji rfl 1 (by rw [hlocal]; exact_mod_cast hrow i ji)
  have hstep₂ := local_paired_step μ hμ a ha hpq ij j rfl 1 (by rw [hlocal]; exact_mod_cast hrow ij j)
  have hc := signedContent_antitone μ hμ
  refine ⟨pairedContent_positive_step_lowerStrict μ hμ _ _ ?_ ?_ hstep₁ ?_,
    pairedContent_positive_step_negative_lowerStrict μ hμ _ _ ?_ ?_ hstep₂ ?_⟩
  · simpa only [contentLevelIndex_level] using ha
  · rw [contentNegativeLevelIndex_level (signedContent μ) a, contentLevelIndex_level (signedContent μ) a]
  · simpa only [contentLevelIndex_level] using contentLevelIndex_tail_strict (signedContent μ) hc a i hi
  · simpa only [contentLevelIndex_level] using ha
  · rw [contentNegativeLevelIndex_level (signedContent μ) a, contentLevelIndex_level (signedContent μ) a]
  · simpa only [contentNegativeLevelIndex, contentLevelIndex_level] using
      contentLevelIndex_tail_strict (signedContent μ) hc (-a) j.rev (by simp [Fin.val_rev, hj]; have := j.isLt; omega)

/-- The analogous inward change for a negative isolated parallelogram
strictly raises both required original compact coordinates. -/
theorem rawParallelogram_minus_inward_rows {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (a : ℝ) (ha : 0 < a)
    (d : UnitaryBlockDatum (contentLevelIndexSet (signedContent μ) a).card
      (contentLevelIndexSet (signedContent μ) (-a)).card)
    (hd : d.IsValid) (hlen : d.length = 1) (k : Fin d.length)
    (hshape : (d.block k).shape = .parallelogramMinus)
    (hlocal : contentLocalTwistedWeight (signedContent μ) a μ = d.lowestWeight)
    (i : Fin (contentLevelIndexSet (signedContent μ) a).card)
    (j : Fin (contentLevelIndexSet (signedContent μ) (-a)).card)
    (hstrict : d.lowestWeight.DirectionalStrict .plus i j) :
    (∀ x, x < contentLevelIndex (signedContent μ) a i →
      μ (contentLevelIndex (signedContent μ) a i) < μ x) ∧
    (∀ x, x < contentNegativeLevelIndex (signedContent μ) a j →
      μ (contentNegativeLevelIndex (signedContent μ) a j) < μ x) := by
  obtain ⟨hpq, hdif⟩ := unitarySingleton_balanced_rows d hd hlen k (Or.inr (Or.inr hshape))
  have hrow (u v) : d.lowestWeight.top u - d.lowestWeight.bottom v = -1 := by
    simpa [UnitaryBlock.orientationOffset, hshape] using hdif u v
  have hi : i.val = 0 := by
    by_contra hn
    let u : Fin (contentLevelIndexSet (signedContent μ) a).card := ⟨0, by have := i.isLt; omega⟩
    have hs := hstrict.1 u (by change u.val < i.val; dsimp [u]; omega)
    have h₁ := hrow u j; have h₂ := hrow i j
    linarith
  have hj : j.val + 1 = (contentLevelIndexSet (signedContent μ) (-a)).card := by
    by_contra hn
    let v : Fin (contentLevelIndexSet (signedContent μ) (-a)).card := ⟨j.val + 1, by have := j.isLt; omega⟩
    have hs := hstrict.2 v (by change j.val < v.val; dsimp [v]; omega)
    have h₁ := hrow i v; have h₂ := hrow i j
    linarith
  let ji : Fin (contentLevelIndexSet (signedContent μ) (-a)).card := ⟨i.val, by rw [← hpq]; exact i.isLt⟩
  let ij : Fin (contentLevelIndexSet (signedContent μ) a).card := ⟨j.val, by rw [hpq]; exact j.isLt⟩
  have hstep₁ := local_paired_step μ hμ a ha hpq i ji rfl (-1) (by rw [hlocal]; exact_mod_cast hrow i ji)
  have hstep₂ := local_paired_step μ hμ a ha hpq ij j rfl (-1) (by rw [hlocal]; exact_mod_cast hrow ij j)
  have hc := signedContent_antitone μ hμ
  refine ⟨pairedContent_negative_step_positive_raiseStrict μ hμ _ _ ?_ ?_ hstep₁ ?_,
    pairedContent_negative_step_raiseStrict μ hμ _ _ ?_ ?_ hstep₂ ?_⟩
  · simpa only [contentLevelIndex_level] using ha
  · rw [contentNegativeLevelIndex_level (signedContent μ) a, contentLevelIndex_level (signedContent μ) a]
  · simpa only [contentLevelIndex_level] using contentLevelIndex_head_strict (signedContent μ) hc a i hi
  · simpa only [contentLevelIndex_level] using ha
  · rw [contentNegativeLevelIndex_level (signedContent μ) a, contentLevelIndex_level (signedContent μ) a]
  · simpa only [contentNegativeLevelIndex, contentLevelIndex_level] using
      contentLevelIndex_head_strict (signedContent μ) hc (-a) j.rev (by simp [Fin.val_rev]; omega)

end ClassicalFPP.SectionFour
