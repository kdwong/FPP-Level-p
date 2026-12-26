import ClassicalFPP.SectionFiveOriginalContents
import ClassicalFPP.SectionFiveProjection

/-! The exterior boundary conditions follow from the original dominant rows. -/

noncomputable section
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

theorem site_distance {n : ℕ} {α : Weight n} (hα : Antitone α)
    {i j : Fin n} (hij : i ≤ j) :
    site α j + 2 * (j.val - i.val) ≤ site α i := by
  have := hα hij
  have := i.isLt
  have := j.isLt
  have : i.val ≤ j.val := hij
  dsimp [site]
  omega

theorem prefixSites_mem_row {n s B : ℕ} (α : Weight n) (hs : s ≤ n)
    (hB : B ∈ prefixSites α s) : B ∈ rowSites α := by
  rw [rowSites_split α hs]
  exact Multiset.mem_add.mpr (Or.inl hB)

theorem prefixSites_count_le_one {n s : ℕ} {α : Weight n} (hα : Antitone α)
    (hs : s ≤ n) (B : ℕ) : (prefixSites α s).count B ≤ 1 := by
  have h := row_count_le_one hα B
  rw [rowSites_split α hs, Multiset.count_add] at h
  omega

/-- At the exceptional exterior site `2a+2`, only the second row occurs.
Its spacing supplies all the boundary inequalities required by the plateau theorem. -/
theorem original_near_boundary {p q : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (hab : zeroLength β ≤ zeroLength α)
    (hB : 2 * zeroLength α + 2 ∈
      prefixSites α (zeroLength α) + prefixSites β (retainedRank β (zeroLength α))) :
    let a := zeroLength α
    let b := zeroLength β
    let s := retainedRank β a
    let hs := (retainedRank_bounds hβ hab).2.2
    let hb := (retainedRank_bounds hβ hab).1
    (prefixSites α a + prefixSites β s).count (2 * a + 2) = 1 ∧
      (∀ i : Fin (s - b), site β (positiveIndex hs hb i) + 2 * (s - b - i.val) ≤ 2 * a + 2) ∧ s < a := by
  intro a b s hs hb
  change 2 * a + 2 ∈ prefixSites α a + prefixSites β s at hB
  have hbs : b ≤ s := hb
  have hsq : s ≤ q := hs
  have hn : 2 * a + 2 ∉ prefixSites α a := by
    intro h
    have := prefix_site_lower hα h
    omega
  have hm : 2 * a + 2 ∈ prefixSites β s := (Multiset.mem_add.mp hB).resolve_left hn
  have hc : (prefixSites β s).count (2 * a + 2) = 1 := by
    have hl : 1 ≤ (prefixSites β s).count (2 * a + 2) := Multiset.one_le_count_iff_mem.mpr hm
    have hu : (prefixSites β s).count (2 * a + 2) ≤ 1 := prefixSites_count_le_one hβ hs _
    omega
  have hcount : (prefixSites α a + prefixSites β s).count (2 * a + 2) = 1 := by
    rw [Multiset.count_add, Multiset.count_eq_zero.mpr hn, zero_add, hc]
  unfold prefixSites SectionFour.segmentMultiset at hm
  simp only [Nat.zero_add] at hm
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
  let k : Fin q := j.castLE (Nat.sub_le q s)
  have hk : site β k = 2 * a + 2 := hj
  have hjlt : j.val < q - s := j.isLt
  refine ⟨hcount, fun i ↦ ?_, ?_⟩
  · have hki : k ≤ positiveIndex hs hb i := by
      change j.val ≤ q - b - (i.val + 1)
      have := i.isLt
      omega
    have hd := site_distance hβ hki
    rw [hk] at hd
    have hdiff : s - b - i.val ≤ (positiveIndex hs hb i).val - k.val := by
      change s - b - i.val ≤ q - b - (i.val + 1) - j.val
      have := i.isLt
      omega
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hdiff) _).trans hd
  · have hpos : 1 ≤ β k := by
      have hz := zero_iff_tail hβ k
      change β k = 0 ↔ q - b ≤ j.val at hz
      omega
    have hsite : 2 * s + 3 ≤ site β k := by
      change 2 * s + 3 ≤ β k + 2 * (q - j.val)
      omega
    rw [hk] at hsite
    omega

/-- Separation from the least exterior site, without additional multiplicity
or boundary-spacing hypotheses. -/
theorem original_first_exterior_gap {p q B : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (hab : zeroLength β ≤ zeroLength α)
    (hB : B ∈ prefixSites α (zeroLength α) + prefixSites β (retainedRank β (zeroLength α)))
    (hmin : ∀ x ∈ prefixSites α (zeroLength α) + prefixSites β (retainedRank β (zeroLength α)), B ≤ x) :
    let a := zeroLength α
    let b := zeroLength β
    let s := retainedRank β a
    let hs := (retainedRank_bounds hβ hab).2.2
    let hb := (retainedRank_bounds hβ hab).1
    (∀ i : Fin (s - b), ((β (positiveIndex hs hb i) : ℝ) + 1) / 2 <
      splitSymplecticContent (sites α β) B) ∧
      (a : ℝ) - s < splitSymplecticContent (sites α β) B := by
  intro a b s hs hb
  let k := fun i ↦ β (positiveIndex hs hb i)
  let r := fun i ↦ i.val + 1 + k i / 2
  let e := fun i ↦ k i % 2
  let exterior := prefixSites α a + prefixSites β s
  have hp : sites α β = residualSites b (a - b) r e exterior := original_residual_sites hα hβ hab
  have hr := positive_positions_strictMono hβ hs hb
  have hr₀ (i) : 1 ≤ r i := by dsimp [r]; omega
  have hrP (i) : r i ≤ a - b := positive_positions_bound β hs hb
    (fun j hj ↦ (retained_iff_tail hβ a j).mpr hj) i
  have he (i) : e i ≤ 1 := by have := Nat.mod_lt (k i) (by decide : 0 < 2); dsimp [e]; omega
  have hab' : b ≤ a := hab
  have hb' : b ≤ s := hb
  have hbound : 2 * b + 2 * (a - b) + 2 ≤ B := by
    have haB : 2 * a + 2 ≤ B := original_exterior_lower hα hβ hB
    omega
  have hcount : exterior.count B ≤ 2 := by
    have h₁ : (prefixSites α a).count B ≤ 1 := prefixSites_count_le_one hα (zeroLength_le α) B
    have h₂ : (prefixSites β s).count B ≤ 1 := prefixSites_count_le_one hβ hs B
    dsimp [exterior]
    rw [Multiset.count_add]
    omega
  have hnear (h : B = 2 * b + 2 * (a - b) + 2) : exterior.count B = 1 ∧
      ∀ i, 2 * b + 2 * r i + e i + 2 * (s - b - i.val) ≤ B := by
    have hBa : B = 2 * a + 2 := by omega
    have hn := original_near_boundary hα hβ hab (hBa ▸ hB)
    refine ⟨by simpa only [hBa] using hn.1, fun i ↦ ?_⟩
    have hi := hn.2.1 i
    rw [(positive_site_parameters β hs hb).1 i] at hi
    simpa only [hBa] using hi
  have hg := residual_exterior_gap b r e exterior hr hr₀ hrP he hmin hbound hcount hnear
  rw [← hp] at hg
  refine ⟨fun i ↦ ?_, ?_⟩
  · have h := hg.1 i
    rw [(positive_site_parameters β hs hb).2 i] at h
    exact h
  · have hm : ((a - b : ℕ) : ℝ) - ((s - b : ℕ) : ℝ) < splitSymplecticContent (sites α β) B := hg.2
    rw [Nat.cast_sub hab', Nat.cast_sub hb'] at hm
    linarith only [hm]

theorem original_exterior_mem_sites {p q B : ℕ} {α : Weight p} {β : Weight q}
    (hβ : Antitone β) (hab : zeroLength β ≤ zeroLength α)
    (hB : B ∈ prefixSites α (zeroLength α) + prefixSites β (retainedRank β (zeroLength α))) :
    B ∈ sites α β := by
  rcases Multiset.mem_add.mp hB with hB | hB
  · exact Multiset.mem_add.mpr (Or.inl (prefixSites_mem_row α (zeroLength_le α) hB))
  · exact Multiset.mem_add.mpr (Or.inr
      (prefixSites_mem_row β (retainedRank_bounds hβ hab).2.2 hB))

/-- Every exterior content lies strictly above every retained paired content
and the entire unmatched string. -/
theorem original_exterior_gap {p q B : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (hab : zeroLength β ≤ zeroLength α)
    (hB : B ∈ prefixSites α (zeroLength α) + prefixSites β (retainedRank β (zeroLength α))) :
    let a := zeroLength α
    let b := zeroLength β
    let s := retainedRank β a
    let hs := (retainedRank_bounds hβ hab).2.2
    let hb := (retainedRank_bounds hβ hab).1
    (∀ i : Fin (s - b), ((β (positiveIndex hs hb i) : ℝ) + 1) / 2 <
      splitSymplecticContent (sites α β) B) ∧
      (a : ℝ) - s < splitSymplecticContent (sites α β) B := by
  intro a b s hs hb
  have hex : ∃ x, x ∈ prefixSites α a + prefixSites β s := ⟨B, hB⟩
  have h₀ := Nat.find_spec hex
  have hmin : ∀ x ∈ prefixSites α a + prefixSites β s, Nat.find hex ≤ x :=
    fun x hx ↦ Nat.find_min' hex hx
  have hg := original_first_exterior_gap hα hβ hab h₀ hmin
  have hc : splitSymplecticContent (sites α β) (Nat.find hex) ≤ splitSymplecticContent (sites α β) B := by
    rw [splitContent_eq_content hα hβ (original_exterior_mem_sites hβ hab h₀),
      splitContent_eq_content hα hβ (original_exterior_mem_sites hβ hab hB)]
    exact content_monotone_on_sites hα hβ
      (original_exterior_mem_sites hβ hab h₀) (original_exterior_mem_sites hβ hab hB) (hmin B hB)
  exact ⟨fun i ↦ (hg.1 i).trans_le hc, hg.2.trans_le hc⟩

/-- Each common zero-tail site has content one half on the original rows. -/
theorem paired_zero_content {p q h : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (hh : 0 < h)
    (hA : h ≤ zeroLength α) (hB : h ≤ zeroLength β) :
    content (sites α β) (2 * h) = 1 / 2 := by
  have rowprops {n : ℕ} {γ : Weight n} (hγ : Antitone γ) (hz : h ≤ zeroLength γ) :
      ((rowSites γ).filter (· < 2 * h)).card = h - 1 ∧ (rowSites γ).count (2 * h) = 1 := by
    have hn : h ≤ n := hz.trans (zeroLength_le γ)
    let i : Fin n := ⟨n - h, by omega⟩
    have hi : γ i = 0 := (zero_iff_tail hγ i).mpr (by dsimp [i]; omega)
    have hs : site γ i = 2 * h := by simp only [site, hi, zero_add]; dsimp [i]; omega
    have hf := row_below_at_index hγ i
    rw [hs] at hf
    refine ⟨by dsimp [i] at hf; omega, ?_⟩
    have hm : 2 * h ∈ rowSites γ := Multiset.mem_map.mpr
      ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), hs⟩
    have := Multiset.one_le_count_iff_mem.mpr hm
    have := row_count_le_one hγ (2 * h)
    omega
  obtain ⟨ha, hca⟩ := rowprops hα hA
  obtain ⟨hb, hcb⟩ := rowprops hβ hB
  simp only [content, sites, Multiset.filter_add, Multiset.card_add, Multiset.count_add,
    ha, hb, hca, hcb]
  norm_num [Nat.cast_sub (show 1 ≤ h by omega)]
  ring

end ClassicalFPP.SectionFive
