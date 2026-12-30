import ClassicalFPP.SectionEightContents

/-! Order of the averages of the folded sites, including repeated absolute values. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight.Sites
variable {ι : Type*} [Fintype ι] (S : Sites ι)

theorem small_iff_unique (i : ι) :
    (S.tie i).card = 1 ↔ ∀ j, S.radius j = S.radius i → j = i := by
  constructor
  · intro h j he
    exact Finset.card_le_one.mp h.le j ((S.mem_tie _ _).mpr he) i (by simp)
  intro h
  have e : S.tie i = {i} := by
    ext j
    rw [mem_tie, Finset.mem_singleton]
    exact ⟨h j, fun he ↦ by rw [he]⟩
  rw [e, Finset.card_singleton]

theorem endpoint_bound {i j : ι} (h : S.radius i < S.radius j) :
    ((S.tie i).card : ℤ) + (S.tie j).card ≤ S.radius j - S.radius i := by
  have := S.tie_bounds i
  have := S.tie_bounds j
  by_cases h4 : S.radius i + 4 ≤ S.radius j
  · omega
  have hij : i ≠ j := fun he ↦ h.ne (congrArg S.radius he)
  have hi : (S.tie i).card = 1 := by
    apply (S.small_iff_unique i).mpr
    intro k hk
    by_contra hki
    have hkj : k ≠ j := by intro he; rw [he] at hk; omega
    have := S.two_step hki hkj hij hk.le h.le
    omega
  have hj : (S.tie j).card = 1 := by
    apply (S.small_iff_unique j).mpr
    intro k hk
    by_contra hkj
    have hik : i ≠ k := by intro he; rw [← he] at hk; omega
    have := S.two_step hij hik (Ne.symm hkj) h.le hk.ge
    omega
  have := S.radius_parity i j
  omega

theorem eq_of_radius_eq {i j : ι} (h : S.radius i = S.radius j) :
    S.twiceContent i = S.twiceContent j := by
  simp only [twiceContent, below, through, h]

theorem twiceContent_mono {i j : ι} (h : S.radius i ≤ S.radius j) :
    S.twiceContent i ≤ S.twiceContent j := by
  suffices ∀ d : ℕ, ∀ i j, S.radius i ≤ S.radius j → S.radius j - S.radius i = (d : ℤ) →
      S.twiceContent i ≤ S.twiceContent j from
    this (S.radius j - S.radius i).toNat i j h (by omega)
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i j hij hd
    rcases hij.eq_or_lt with he|hlt
    · exact (S.eq_of_radius_eq he).le
    by_cases he : ∃ k, S.radius i < S.radius k ∧ S.radius k < S.radius j
    · obtain ⟨k,ha,hb⟩ := he
      exact (ih (S.radius k - S.radius i).toNat (by omega) i k ha.le (by omega)).trans
        (ih (S.radius j - S.radius k).toNat (by omega) k j hb.le (by omega))
    have ht : S.through i = S.below j := by
      ext k
      rw [mem_through,mem_below]
      exact ⟨fun h ↦ h.trans_lt hlt, fun h ↦ le_of_not_gt fun h' ↦ he ⟨k,h',h⟩⟩
    have := S.cardinality i
    have := S.cardinality j
    have := S.endpoint_bound hlt
    have := congrArg Finset.card ht
    unfold twiceContent
    omega

theorem content_mono {i j : ι} (h : S.radius i ≤ S.radius j) :
    S.content i ≤ S.content j :=
  div_le_div_of_nonneg_right (by exact_mod_cast S.twiceContent_mono h) (by norm_num)

/-- Consecutive equal compact entries cannot straddle a content gap greater than one. -/
theorem content_close {i j : ι} (h : S.radius j ≤ S.radius i + 4) :
    S.content j ≤ S.content i + 1 := by
  rcases le_or_gt (S.radius j) (S.radius i) with he|he
  · exact (S.content_mono he).trans (le_add_of_nonneg_right zero_le_one)
  have ht : S.through i ⊆ S.below j := fun k hk ↦ (S.mem_below _ _).mpr
    (((S.mem_through _ _).mp hk).trans_lt he)
  have := Finset.card_le_card ht
  have := S.cardinality i
  have := S.cardinality j
  have := S.tie_bounds i
  have := S.tie_bounds j
  have hv : S.twiceContent j ≤ S.twiceContent i + 2 := by unfold twiceContent; omega
  unfold content
  have hv' : (S.twiceContent j : ℝ) ≤ S.twiceContent i + 2 := by exact_mod_cast hv
  linarith

end ClassicalFPP.SectionEight.Sites
