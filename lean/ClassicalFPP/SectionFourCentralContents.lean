import ClassicalFPP.SectionFourPlateauDecomposition
import Mathlib.Order.Interval.Finset.Fin

/-! The signed contents of the central normal form in Lemma 4.4. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionFour

private theorem card_filter_sites {n : ℕ} (μ : Fin n → ℤ) (p : ℕ → Prop)
    [DecidablePred p] :
    ((absoluteSites μ).filter p).card =
      (Finset.univ.filter fun i ↦ p (site μ i).natAbs).card := by
  rw [absoluteSites, Multiset.filter_map, Multiset.card_map]
  rfl

/-- Duality negates and reverses the shifted sites. -/
theorem dualWeight_site {n : ℕ} (μ : Fin n → ℤ) (i : Fin n) :
    site (dualWeight μ) i = -site μ i.rev := by
  have hi := i.isLt
  simp only [site, dualWeight, Fin.val_rev]
  omega

theorem dualWeight_absoluteSites {n : ℕ} (μ : Fin n → ℤ) :
    absoluteSites (dualWeight μ) = absoluteSites μ := by
  simp only [absoluteSites, dualWeight_site, Int.natAbs_neg]
  change Finset.univ.val.map ((fun i ↦ (site μ i).natAbs) ∘ (Fin.revPerm : Equiv.Perm (Fin n))) = _
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem dualWeight_signedContent {n : ℕ} (μ : Fin n → ℤ) (i : Fin n) :
    signedContent (dualWeight μ) i = -signedContent μ i.rev := by
  simp only [signedContent, dualWeight_site, dualWeight_absoluteSites,
    Int.sign_neg, Int.cast_neg, Int.natAbs_neg, neg_mul]

/-- Removing larger absolute sites leaves the contents at every retained site unchanged. -/
theorem splitSymplecticContent_add_above (inside outside : Multiset ℕ) (B : ℕ)
    (h : ∀ x ∈ outside, B < x) :
    splitSymplecticContent (inside + outside) B = splitSymplecticContent inside B := by
  have hf : outside.filter (· < B) = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx hlt ↦ (h x hx).asymm hlt
  have hc : outside.count B = 0 :=
    Multiset.count_eq_zero.mpr fun hb ↦ (lt_irrefl B) (h B hb)
  simp only [splitSymplecticContent, Multiset.filter_add, Multiset.count_add, hf, hc, add_zero]

theorem absoluteSites_centralWeight {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) :
    absoluteSites (centralWeight μ) = centralSites μ := by
  rw [centralSites_eq_segment μ hμ]
  unfold absoluteSites segmentMultiset
  apply congrArg (Multiset.map · Finset.univ.val)
  funext i
  rw [central_site_eq]
  rfl

/-- The central weight has the original signed contents at the retained positions. -/
theorem centralWeight_signedContent {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i : Fin (centralRank μ)) :
    signedContent (centralWeight μ) i = signedContent μ (centralIndex μ i) := by
  simp only [signedContent, central_site_eq, absoluteSites_centralWeight μ hμ]
  rw [← centralSites_add_exteriorSites μ]
  rw [splitSymplecticContent_add_above]
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hx
  exact central_site_lt_exterior μ hμ _ k
    (Finset.mem_filter.mp (centralIndex_mem μ hμ i)).2
    (lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_val.mp hk)).2)

/-- Each mirrored pair of the central normal form has absolute content one half. -/
theorem central_normal_pair_content {n s j b : ℕ} (μ : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (i : Fin n) (hi : i.val < s) :
    splitSymplecticContent (absoluteSites μ) (site μ i).natAbs = 1 / 2 := by
  have hi₀ := i.isLt
  have hy : site μ i = (n : ℤ) - 2 * i.val := by
    rw [site, hform, if_pos (by omega)]
    omega
  have hB : (site μ i).natAbs = n - 2 * i.val := by
    have h := Int.natCast_natAbs (site μ i)
    rw [hy, abs_of_pos (by omega)] at h
    omega
  have hlt (k : Fin n) : (site μ k).natAbs < n - 2 * i.val ↔ i < k ∧ k < i.rev := by
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, abs_lt]
    have hk := k.isLt
    simp only [site, hform, Fin.lt_def, Fin.val_rev]
    split_ifs <;> omega
  have heq (k : Fin n) : n - 2 * i.val = (site μ k).natAbs ↔ k = i ∨ k = i.rev := by
    have h := Int.natCast_natAbs (site μ k)
    have hk := k.isLt
    simp only [Fin.ext_iff, Fin.val_rev]
    rcases le_total 0 (site μ k) with hp | hn
    · rw [abs_of_nonneg hp] at h
      simp only [site, hform] at h hp ⊢
      split_ifs at h hp ⊢ <;> omega
    · rw [abs_of_nonpos hn] at h
      simp only [site, hform] at h hn ⊢
      split_ifs at h hn ⊢ <;> omega
  have hsmall : ((absoluteSites μ).filter (· < (site μ i).natAbs)).card = n - 2 * i.val - 2 := by
    rw [hB, card_filter_sites]
    have he : (Finset.univ.filter fun k ↦ (site μ k).natAbs < n - 2 * i.val) =
        Finset.Ioo i i.rev := by ext k; simp [hlt]
    rw [he, Fin.card_Ioo, Fin.val_rev]
    omega
  have hcount : (absoluteSites μ).count (site μ i).natAbs = 2 := by
    rw [hB, Multiset.count_eq_card_filter_eq, card_filter_sites]
    have he : (Finset.univ.filter fun k ↦ n - 2 * i.val = (site μ k).natAbs) =
        {i, i.rev} := by ext k; simp [heq]
    rw [he, Finset.card_pair (by intro he; have := congrArg Fin.val he; simp only [Fin.val_rev] at this; omega)]
  have hsmall' : (((absoluteSites μ).filter (· < (site μ i).natAbs)).card : ℝ) =
      (n : ℝ) - 2 * i.val - 2 := by
    rw [hsmall]
    push_cast [show 2 * i.val ≤ n by omega, show 2 ≤ n - 2 * i.val by omega]
    ring
  have hB' : ((site μ i).natAbs : ℝ) = (n : ℝ) - 2 * i.val := by
    rw [hB, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [splitSymplecticContent, hsmall', hB', hcount]
  norm_num

/-- The unmatched coordinates of the central normal form have content zero. -/
theorem central_normal_unmatched_content {n s j b : ℕ} (μ : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (i : Fin n) (hi : s ≤ i.val) (hi' : i.val < n - s) :
    signedContent μ i = 0 := by
  have hi₀ := i.isLt
  let a : Fin n := ⟨s, by omega⟩
  have ha : site μ a = if 0 < j then (n : ℤ) - 2 * s else (n : ℤ) - 2 * s - 1 := by
    simp only [site, hform, a]
    split_ifs <;> omega
  have hapos : 0 ≤ site μ a := by rw [ha]; split_ifs <;> omega
  have haabs := Int.natCast_natAbs (site μ a)
  rw [abs_of_nonneg hapos] at haabs
  have hbound : (site μ i).natAbs ≤ (site μ a).natAbs := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, haabs, abs_le, ha]
    simp only [site, hform]
    split_ifs <;> omega
  have hsmall : (site μ a).natAbs - 1 ≤
      ((absoluteSites μ).filter (· < (site μ a).natAbs)).card := by
    rw [card_filter_sites]
    by_cases hj : 0 < j
    · have hsub : Finset.Ioc a a.rev ⊆
          Finset.univ.filter (fun k ↦ (site μ k).natAbs < (site μ a).natAbs) := by
        intro k hk
        obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ioc.mp hk
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, haabs, abs_lt, ha, if_pos hj]
        have hk₀ := k.isLt
        simp only [Fin.lt_def, Fin.le_def, Fin.val_rev, a] at hk₁ hk₂
        simp only [site, hform]
        split_ifs <;> omega
      have hc := Finset.card_le_card hsub
      rw [Fin.card_Ioc] at hc
      change n - (s + 1) - s ≤
        (Finset.univ.filter fun k ↦ (site μ k).natAbs < (site μ a).natAbs).card at hc
      rw [ha, if_pos hj] at haabs
      omega
    · have hsub : Finset.Ioo a a.rev ⊆
          Finset.univ.filter (fun k ↦ (site μ k).natAbs < (site μ a).natAbs) := by
        intro k hk
        obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ioo.mp hk
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, haabs, abs_lt, ha, if_neg hj]
        have hk₀ := k.isLt
        simp only [Fin.lt_def, Fin.val_rev, a] at hk₁ hk₂
        simp only [site, hform]
        split_ifs <;> omega
      have hc := Finset.card_le_card hsub
      rw [Fin.card_Ioo] at hc
      change n - (s + 1) - s - 1 ≤
        (Finset.univ.filter fun k ↦ (site μ k).natAbs < (site μ a).natAbs).card at hc
      rw [ha, if_neg hj] at haabs
      omega
  have hz : splitSymplecticContent (absoluteSites μ) (site μ a).natAbs = 0 := by
    by_cases hzero : (site μ a).natAbs = 0
    · rw [hzero, content_zero]
    · have hsmall' : ((site μ a).natAbs : ℝ) - 1 ≤
          (((absoluteSites μ).filter (· < (site μ a).natAbs)).card : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hsmall
        rw [Nat.cast_sub (by omega), Nat.cast_one] at h
        exact h
      unfold splitSymplecticContent
      apply max_eq_left
      have ht : 0 ≤ (((absoluteSites μ).count (site μ a).natAbs - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
  have hm : Antitone μ := by
    intro k l hkl
    rw [hform k, hform l]
    change k.val ≤ l.val at hkl
    split_ifs <;> omega
  have hc := absoluteContent_monotone μ hm i a hbound
  rw [hz] at hc
  have hiabs : splitSymplecticContent (absoluteSites μ) (site μ i).natAbs = 0 :=
    le_antisymm hc (le_max_left _ _)
  rw [signedContent, hiabs, mul_zero]

/-- The complete signed-content formula for the central compact normal form. -/
theorem central_normal_signedContent {n s j b : ℕ} (μ : Fin n → ℤ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (i : Fin n) :
    signedContent μ i = if i.val < s then 1 / 2 else if i.val < n - s then 0 else -1 / 2 := by
  have hi₀ := i.isLt
  by_cases hi : i.val < s
  · rw [if_pos hi, signedContent_of_nonneg μ i, central_normal_pair_content μ hlen hform i hi]
    simp only [site, hform, if_pos (show i.val < s + j by omega)]
    omega
  · rw [if_neg hi]
    by_cases hi' : i.val < n - s
    · rw [if_pos hi']
      exact central_normal_unmatched_content μ hlen hform i (by omega) hi'
    · rw [if_neg hi']
      have hr : i.rev.val < s := by simp only [Fin.val_rev]; omega
      have hpair := central_normal_pair_content μ hlen hform i.rev hr
      have hy : site μ i = -site μ i.rev := by
        simp only [site, hform, Fin.val_rev]
        split_ifs <;> omega
      have hneg : site μ i ≤ 0 := by
        simp only [site, hform]
        split_ifs <;> omega
      rw [signedContent_of_nonpos μ i hneg, hy, Int.natAbs_neg, hpair]
      norm_num

/-- The original central interval has precisely the asserted compact weight
and half-integral paired contents, up to duality. -/
theorem central_weight_and_contents {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) :
    ∃ s j b : ℕ, 2 * s + j + b = centralRank μ ∧
      ∃ ν : Fin (centralRank μ) → ℤ,
        (ν = centralWeight μ ∨ ν = dualWeight (centralWeight μ)) ∧
        (∀ i, ν i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) ∧
        ∀ i, signedContent ν i =
          if i.val < s then 1 / 2 else if i.val < centralRank μ - s then 0 else -1 / 2 := by
  obtain ⟨s, j, b, hn, h | h⟩ := central_normal_form_of_contents μ hμ
  · exact ⟨s, j, b, hn, centralWeight μ, Or.inl rfl, h,
      central_normal_signedContent _ hn h⟩
  · exact ⟨s, j, b, hn, dualWeight (centralWeight μ), Or.inr rfl, h,
      central_normal_signedContent _ hn h⟩

end ClassicalFPP.SectionFour
