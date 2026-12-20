import ClassicalFPP.SectionFourAmbientBoundaryChoice
import ClassicalFPP.SectionFourLocalReversalSites

/-! A safe lowered row exists at every actual paired coarse block. -/

noncomputable section
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private def lastFiberIndex {N M r : ℕ} (f : Fin N → Fin M) (k : Fin M)
    (hc : (Finset.univ.filter (fun i ↦ f i = k)).card = r) (hr : 0 < r) : Fin N :=
  (Finset.univ.filter (fun i ↦ f i = k)).orderEmbOfFin hc ⟨r - 1, by omega⟩

private theorem lastFiberIndex_mem {N M r : ℕ} (f : Fin N → Fin M) (k : Fin M)
    (hc : (Finset.univ.filter (fun i ↦ f i = k)).card = r) (hr : 0 < r) :
    f (lastFiberIndex f k hc hr) = k :=
  (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ hc ⟨r - 1, by omega⟩)).2

private theorem lastFiberIndex_max {N M r : ℕ} (f : Fin N → Fin M) (k : Fin M)
    (hc : (Finset.univ.filter (fun i ↦ f i = k)).card = r) (hr : 0 < r)
    (i : Fin N) (hi : f i = k) : i ≤ lastFiberIndex f k hc hr := by
  let S := Finset.univ.filter (fun i ↦ f i = k)
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  let t := (S.orderIsoOfFin hc).symm ⟨i, hiS⟩
  have he : S.orderEmbOfFin hc t = i :=
    congrArg Subtype.val ((S.orderIsoOfFin hc).apply_symm_apply ⟨i, hiS⟩)
  have ht : t ≤ (⟨r - 1, by omega⟩ : Fin r) := by change t.val ≤ r - 1; have := t.isLt; omega
  exact he ▸ (S.orderEmbOfFin hc).monotone ht

private theorem level_surjective {n : ℕ} (s : Fin n → ℝ) (a : ℝ)
    (i : Fin n) (hi : s i = a) : ∃ t, contentLevelIndex s a t = i := by
  let S := contentLevelIndexSet s a
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  exact ⟨(S.orderIsoOfFin rfl).symm ⟨i, hiS⟩,
    congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hiS⟩)⟩

private theorem negative_level_surjective {n : ℕ} (s : Fin n → ℝ)
    (i : Fin n) (hi : s i = -1) : ∃ t, contentNegativeLevelIndex s 1 t = i := by
  obtain ⟨t, ht⟩ := level_surjective s (-1) i hi
  exact ⟨t.rev, by simpa only [contentNegativeLevelIndex, Fin.rev_rev] using ht⟩

private theorem realSign_one_pos {x : ℝ} (h : Real.sign x = 1) : 0 < x := by
  by_contra hn
  rcases lt_or_eq_of_le (le_of_not_gt hn) with hx | hx
  · rw [Real.sign_of_neg hx] at h; norm_num at h
  · rw [hx, Real.sign_zero] at h; norm_num at h

private theorem unitaryBlock_terminal_difference (b : UnitaryBlock) (hb : b.IsValid) :
    |(b.bottomSize : ℝ) - b.topSize + 2 * b.orientationOffset| ≤ 1 := by
  have hs := hb.2.1
  cases hh : b.shape <;> simp only [hh] at hs <;>
    simp only [UnitaryBlock.orientationOffset, hh]
  all_goals first
    | have he : (b.topSize : ℝ) = b.bottomSize := by exact_mod_cast hs
      rw [he]; norm_num
    | rcases hs with hs | hs
      all_goals
        have he : (b.topSize : ℝ) + 1 = b.bottomSize ∨
            (b.bottomSize : ℝ) + 1 = b.topSize := by
          first | exact Or.inl (by exact_mod_cast hs) | exact Or.inr (by exact_mod_cast hs)
        rcases he with he | he <;> rw [abs_le] <;> constructor <;> linarith

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
local notation "c" => signedContent μ
local notation "s" => signContentGrading c
local notation "p" => (contentLevelIndexSet s 1).card
local notation "q" => (contentLevelIndexSet s (-1)).card
variable (d : UnitaryBlockDatum
    (contentLevelIndexSet (signContentGrading (signedContent μ)) 1).card
    (contentLevelIndexSet (signContentGrading (signedContent μ)) (-1)).card)
  (hd : d.IsValid)
  (hlocal : contentLocalTwistedWeight (signContentGrading (signedContent μ)) 1 μ = d.lowestWeight)
include hμ hd hlocal

/-- Both lowered-row alternatives are tested against the original full
compact row, including all zero-content spectator coordinates. -/
theorem coarseBlock_exists_safe_lowered_row (k : Fin d.length)
    (hr : 0 < (d.block k).topSize) (hs : 0 < (d.block k).bottomSize) :
    (∃ i : Fin p, d.topBlock i = k ∧ UnitaryWeight.LowerStrict d.lowestWeight.top i ∧
      ∀ a, contentLevelIndex s 1 i < a → μ a < μ (contentLevelIndex s 1 i)) ∨
    (∃ j : Fin q, d.bottomBlock j = k ∧ UnitaryWeight.LowerStrict d.lowestWeight.bottom j ∧
      ∀ a, a < contentNegativeLevelIndex s 1 j → μ (contentNegativeLevelIndex s 1 j) < μ a) := by
  let i := lastFiberIndex d.topBlock k (hd.2.2.1 k) hr
  let j := lastFiberIndex d.bottomBlock k (hd.2.2.2.1 k) hs
  have hi := lastFiberIndex_mem d.topBlock k (hd.2.2.1 k) hr
  have hj := lastFiberIndex_mem d.bottomBlock k (hd.2.2.2.1 k) hs
  let I := contentLevelIndex s 1 i
  let J := contentNegativeLevelIndex s 1 j
  have hp : 0 < c I := realSign_one_pos (contentLevelIndex_level s 1 i)
  have hct := coarseBlockContent_top_eq μ hμ d hd hlocal i
  have hcb := coarseBlockContent_bottom_eq μ hμ d hd hlocal j
  rw [hi] at hct
  rw [hj] at hcb
  have hpair : c J = -c I := by change _ = -_ ; linarith
  have htail : ∀ a, I < a → c a < c I := by
    intro a ha
    have hle := signedContent_antitone μ hμ ha.le
    by_contra hn
    have he : c a = c I := le_antisymm hle (le_of_not_gt hn)
    obtain ⟨u, rfl⟩ := level_surjective s 1 a (Real.sign_of_pos (by linarith : 0 < c a))
    have hu : i < u := (contentLevelIndex s 1).lt_iff_lt.mp ha
    have hc := coarseBlockContent_top_eq μ hμ d hd hlocal u
    have hblock : d.topBlock u = k := hd.2.1.injective (by linarith)
    exact (not_lt_of_ge (lastFiberIndex_max d.topBlock k (hd.2.2.1 k) hr u hblock)) hu
  have hhead : ∀ a, a < J → c J < c a := by
    intro a ha
    have hle := signedContent_antitone μ hμ ha.le
    by_contra hn
    have he : c a = c J := le_antisymm (le_of_not_gt hn) hle
    obtain ⟨u, rfl⟩ := negative_level_surjective s a (Real.sign_of_neg (by linarith : c a < 0))
    have hu : j < u := Fin.rev_lt_rev.mp ((contentLevelIndex s (-1)).lt_iff_lt.mp ha)
    have hc := coarseBlockContent_bottom_eq μ hμ d hd hlocal u
    have hblock : d.bottomBlock u = k := hd.2.1.injective (by linarith)
    exact (not_lt_of_ge (lastFiberIndex_max d.bottomBlock k (hd.2.2.2.1 k) hs u hblock)) hu
  have hclose : |site μ I + site μ J| ≤ 1 := by
    let t : Fin (d.block k).topSize := ⟨(d.block k).topSize - 1, by omega⟩
    let u : Fin (d.block k).bottomSize := ⟨(d.block k).bottomSize - 1, by omega⟩
    have ht := unitaryDatum_top_progression d hd k t
    have hb := unitaryDatum_bottom_progression d hd k u
    change unitaryTopSite d.lowestWeight i = _ at ht
    change unitaryBottomSite d.lowestWeight j = _ at hb
    have hsa := signContentGrading_antitone c (signedContent_antitone μ hμ)
    have hti := contentLocalTwistedWeight_top_site s hsa 1 zero_lt_one μ i
    have hbj := contentLocalTwistedWeight_bottom_site s hsa 1 zero_lt_one μ j
    rw [hlocal] at hti hbj
    have htv : (t.val : ℝ) = (d.block k).topSize - 1 := by
      dsimp [t]
      rw [Nat.cast_sub (by omega : 1 ≤ (d.block k).topSize)]
      norm_num
    have huv : (u.val : ℝ) = (d.block k).bottomSize - 1 := by
      dsimp [u]
      rw [Nat.cast_sub (by omega : 1 ≤ (d.block k).bottomSize)]
      norm_num
    have he : ((site μ I + site μ J : ℤ) : ℝ) =
        ((d.block k).bottomSize : ℝ) - (d.block k).topSize + 2 * (d.block k).orientationOffset := by
      simp only [unitaryBlockTopProgression, unitaryBlockBottomProgression, htv, huv] at ht hb
      push_cast
      linarith
    have hbnd := unitaryBlock_terminal_difference (d.block k) (hd.1 k)
    rw [← he] at hbnd
    exact_mod_cast hbnd
  rcases pairedContent_strict_boundary μ hμ I J hp hpair hclose htail hhead with h | h
  · refine Or.inl ⟨i, hi, ?_, h⟩
    intro a ha
    have hm := h _ ((contentLevelIndex s 1).strictMono ha)
    rw [← hlocal, coarse_contentLocalTwistedWeight_top s (signContentGrading_values c) μ a,
      coarse_contentLocalTwistedWeight_top s (signContentGrading_values c) μ i]
    have hmR : (μ (contentLevelIndex s 1 a) : ℝ) < μ I := by exact_mod_cast hm
    linarith
  · refine Or.inr ⟨j, hj, ?_, h⟩
    intro a ha
    have hidx : contentNegativeLevelIndex s 1 a < contentNegativeLevelIndex s 1 j :=
      (contentLevelIndex s (-1)).strictMono (Fin.rev_lt_rev.mpr ha)
    have hm := h _ hidx
    rw [← hlocal, coarse_contentLocalTwistedWeight_bottom s (signContentGrading_values c) μ a,
      coarse_contentLocalTwistedWeight_bottom s (signContentGrading_values c) μ j]
    have hmR : (μ J : ℝ) < μ (contentNegativeLevelIndex s 1 a) := by exact_mod_cast hm
    linarith

end ClassicalFPP.SectionFour
