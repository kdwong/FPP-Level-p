import ClassicalFPP.SectionFourAmbientBoundaryChoice
import ClassicalFPP.SectionFourContentLevelBlockContents
import ClassicalFPP.SectionFourLocalReversalSites

/-! Safe lowered rows in an arbitrary actual odd monotone content factor. -/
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

private theorem negative_level_surjective {n : ℕ} (s : Fin n → ℝ) (a : ℝ)
    (i : Fin n) (hi : s i = -a) : ∃ t, contentNegativeLevelIndex s a t = i := by
  obtain ⟨t, ht⟩ := level_surjective s (-a) i hi
  exact ⟨t.rev, by simpa only [contentNegativeLevelIndex, Fin.rev_rev] using ht⟩

private theorem positive_of_oddMonotone (F : ℝ → ℝ) (hm : Monotone F)
    (ho : ∀ x, F (-x) = -F x) {x : ℝ} (hx : 0 < F x) : 0 < x := by
  have hz : F 0 = 0 := by have h := ho 0; rw [neg_zero] at h; linarith
  by_contra hn
  have h := hm (le_of_not_gt hn)
  rw [hz] at h
  linarith

private theorem level_top_coordinate {n : ℕ} (s : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
    (μ : Fin n → ℤ) (i : Fin (contentLevelIndexSet s a).card) :
    (contentLocalTwistedWeight s a μ).top i = (μ (contentLevelIndex s a i) : ℝ) +
      (contentLevelIndexSet s (-a)).card + 2 * contentBelowCount s (-a) := by
  dsimp only [contentLocalTwistedWeight]
  rw [symplecticRadicalWeightCoefficient_positive_level s a ha _ (contentLevelIndex_level s a i)]
  push_cast
  ring

private theorem level_bottom_coordinate {n : ℕ} (s : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
    (μ : Fin n → ℤ) (i : Fin (contentLevelIndexSet s (-a)).card) :
    (contentLocalTwistedWeight s a μ).bottom i = -(μ (contentNegativeLevelIndex s a i) : ℝ) +
      (contentLevelIndexSet s a).card + 2 * contentAboveCount s a := by
  dsimp only [contentLocalTwistedWeight]
  rw [symplecticRadicalWeightCoefficient_negative_level s a ha _ (contentNegativeLevelIndex_level s a i)]
  push_cast
  ring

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

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x) (rlevel : ℝ) (hrlevel : 0 < rlevel)
local notation "c" => signedContent μ
local notation "s" => F ∘ signedContent μ
local notation "p" => (contentLevelIndexSet s rlevel).card
local notation "q" => (contentLevelIndexSet s (-rlevel)).card
variable (d : UnitaryBlockDatum
    (contentLevelIndexSet (F ∘ signedContent μ) rlevel).card
    (contentLevelIndexSet (F ∘ signedContent μ) (-rlevel)).card)
  (hd : d.IsValid)
  (hlocal : contentLocalTwistedWeight (F ∘ signedContent μ) rlevel μ = d.lowestWeight)
include hμ hmono hodd hrlevel hd hlocal

/-- Both lowered-row alternatives are tested against the original full
compact row, including all zero-content spectator coordinates. -/
theorem contentLevelBlock_exists_safe_lowered_row (k : Fin d.length)
    (hr : 0 < (d.block k).topSize) (hs : 0 < (d.block k).bottomSize) :
    (∃ i : Fin p, d.topBlock i = k ∧ UnitaryWeight.LowerStrict d.lowestWeight.top i ∧
      ∀ a, contentLevelIndex s rlevel i < a → μ a < μ (contentLevelIndex s rlevel i)) ∨
    (∃ j : Fin q, d.bottomBlock j = k ∧ UnitaryWeight.LowerStrict d.lowestWeight.bottom j ∧
      ∀ a, a < contentNegativeLevelIndex s rlevel j → μ (contentNegativeLevelIndex s rlevel j) < μ a) := by
  let i := lastFiberIndex d.topBlock k (hd.2.2.1 k) hr
  let j := lastFiberIndex d.bottomBlock k (hd.2.2.2.1 k) hs
  have hi := lastFiberIndex_mem d.topBlock k (hd.2.2.1 k) hr
  have hj := lastFiberIndex_mem d.bottomBlock k (hd.2.2.2.1 k) hs
  let I := contentLevelIndex s rlevel i
  let J := contentNegativeLevelIndex s rlevel j
  have hp : 0 < c I := positive_of_oddMonotone F hmono hodd (by change 0 < s I; rw [contentLevelIndex_level s rlevel i]; exact hrlevel)
  have hct := contentLevelBlockContent_top_eq μ hμ F hmono hodd rlevel hrlevel d hd hlocal i
  have hcb := contentLevelBlockContent_bottom_eq μ hμ F hmono hodd rlevel hrlevel d hd hlocal j
  rw [hi] at hct
  rw [hj] at hcb
  have hpair : c J = -c I := by change _ = -_ ; linarith
  have htail : ∀ a, I < a → c a < c I := by
    intro a ha
    have hle := signedContent_antitone μ hμ ha.le
    by_contra hn
    have he : c a = c I := le_antisymm hle (le_of_not_gt hn)
    obtain ⟨u, rfl⟩ := level_surjective s rlevel a (by change F (c a) = rlevel; rw [he]; exact contentLevelIndex_level s rlevel i)
    have hu : i < u := (contentLevelIndex s rlevel).lt_iff_lt.mp ha
    have hc := contentLevelBlockContent_top_eq μ hμ F hmono hodd rlevel hrlevel d hd hlocal u
    have hblock : d.topBlock u = k := hd.2.1.injective (by linarith)
    exact (not_lt_of_ge (lastFiberIndex_max d.topBlock k (hd.2.2.1 k) hr u hblock)) hu
  have hhead : ∀ a, a < J → c J < c a := by
    intro a ha
    have hle := signedContent_antitone μ hμ ha.le
    by_contra hn
    have he : c a = c J := le_antisymm (le_of_not_gt hn) hle
    obtain ⟨u, rfl⟩ := negative_level_surjective s rlevel a (by change F (c a) = -rlevel; rw [he]; exact contentNegativeLevelIndex_level s rlevel j)
    have hu : j < u := Fin.rev_lt_rev.mp ((contentLevelIndex s (-rlevel)).lt_iff_lt.mp ha)
    have hc := contentLevelBlockContent_bottom_eq μ hμ F hmono hodd rlevel hrlevel d hd hlocal u
    have hblock : d.bottomBlock u = k := hd.2.1.injective (by linarith)
    exact (not_lt_of_ge (lastFiberIndex_max d.bottomBlock k (hd.2.2.2.1 k) hs u hblock)) hu
  have hclose : |site μ I + site μ J| ≤ 1 := by
    let t : Fin (d.block k).topSize := ⟨(d.block k).topSize - 1, by omega⟩
    let u : Fin (d.block k).bottomSize := ⟨(d.block k).bottomSize - 1, by omega⟩
    have ht := unitaryDatum_top_progression d hd k t
    have hb := unitaryDatum_bottom_progression d hd k u
    change unitaryTopSite d.lowestWeight i = _ at ht
    change unitaryBottomSite d.lowestWeight j = _ at hb
    have hsa := hmono.comp_antitone (signedContent_antitone μ hμ)
    have hti := contentLocalTwistedWeight_top_site s hsa rlevel hrlevel μ i
    have hbj := contentLocalTwistedWeight_bottom_site s hsa rlevel hrlevel μ j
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
    have hm := h _ ((contentLevelIndex s rlevel).strictMono ha)
    rw [← hlocal, level_top_coordinate s rlevel hrlevel μ a,
      level_top_coordinate s rlevel hrlevel μ i]
    have hmR : (μ (contentLevelIndex s rlevel a) : ℝ) < μ I := by exact_mod_cast hm
    linarith
  · refine Or.inr ⟨j, hj, ?_, h⟩
    intro a ha
    have hidx : contentNegativeLevelIndex s rlevel a < contentNegativeLevelIndex s rlevel j :=
      (contentLevelIndex s (-rlevel)).strictMono (Fin.rev_lt_rev.mpr ha)
    have hm := h _ hidx
    rw [← hlocal, level_bottom_coordinate s rlevel hrlevel μ a,
      level_bottom_coordinate s rlevel hrlevel μ j]
    have hmR : (μ J : ℝ) < μ (contentNegativeLevelIndex s rlevel a) := by exact_mod_cast hm
    linarith

end ClassicalFPP.SectionFour
