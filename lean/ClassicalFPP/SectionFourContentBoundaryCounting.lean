import ClassicalFPP.SectionFourContents

/-! Universal inward content inequalities, with all site multiplicities retained. -/

noncomputable section
open scoped Classical
set_option maxHeartbeats 600000

namespace ClassicalFPP.SectionFour

/-- The content before truncation at zero. -/
def splitSymplecticRawContent (sites : Multiset ℕ) (b : ℕ) : ℝ :=
  b - 1 - ((sites.filter (· < b)).card : ℝ) - ((sites.count b - 1 : ℕ) : ℝ) / 2

private theorem filter_lt_succ_card (sites : Multiset ℕ) (b : ℕ) :
    (sites.filter (· < b + 1)).card = (sites.filter (· < b)).card + sites.count b := by
  induction sites using Multiset.induction_on with
  | empty => simp
  | @cons a sites ih =>
    by_cases h : a < b
    · have hs : a < b + 1 := by omega
      have he : a ≠ b := by omega
      rw [Multiset.filter_cons_of_pos (p := fun x : ℕ ↦ x < b + 1) _ hs,
        Multiset.filter_cons_of_pos (p := fun x : ℕ ↦ x < b) _ h,
        Multiset.card_cons, Multiset.card_cons, Multiset.count_cons_of_ne (Ne.symm he), ih]
      omega
    · by_cases he : a = b
      · subst a
        rw [Multiset.filter_cons_of_pos (p := fun x : ℕ ↦ x < b + 1) _ (Nat.lt_succ_self b),
          Multiset.filter_cons_of_neg (p := fun x : ℕ ↦ x < b) _ (lt_irrefl b), Multiset.card_cons,
          Multiset.count_cons_self, ih]
        omega
      · have hs : ¬ a < b + 1 := by omega
        rw [Multiset.filter_cons_of_neg (p := fun x : ℕ ↦ x < b + 1) _ hs,
          Multiset.filter_cons_of_neg (p := fun x : ℕ ↦ x < b) _ h,
          Multiset.count_cons_of_ne (Ne.symm he), ih]

/-- The raw one-step content recurrence at two occurring neighboring sites. -/
theorem splitSymplecticRawContent_succ_difference (sites : Multiset ℕ) (b : ℕ)
    (hb : b ∈ sites) (hs : b + 1 ∈ sites) :
    splitSymplecticRawContent sites (b + 1) - splitSymplecticRawContent sites b =
      1 - ((sites.count b : ℝ) + sites.count (b + 1)) / 2 := by
  have hc : 1 ≤ sites.count b := Multiset.count_pos.mpr hb
  have hd : 1 ≤ sites.count (b + 1) := Multiset.count_pos.mpr hs
  unfold splitSymplecticRawContent
  rw [filter_lt_succ_card]
  rw [Nat.cast_sub hc, Nat.cast_sub hd]
  push_cast
  ring

/-- The raw two-step recurrence only requires the endpoint sites to occur. -/
theorem splitSymplecticRawContent_add_two_difference (sites : Multiset ℕ) (b : ℕ)
    (hb : b ∈ sites) (hs : b + 2 ∈ sites) :
    splitSymplecticRawContent sites (b + 2) - splitSymplecticRawContent sites b =
      2 - (sites.count (b + 1) : ℝ) - ((sites.count b : ℝ) + sites.count (b + 2)) / 2 := by
  have hc : 1 ≤ sites.count b := Multiset.count_pos.mpr hb
  have hd : 1 ≤ sites.count (b + 2) := Multiset.count_pos.mpr hs
  have hf : (sites.filter (· < b + 2)).card =
      (sites.filter (· < b)).card + sites.count b + sites.count (b + 1) := by
    simpa only [Nat.add_assoc] using (filter_lt_succ_card sites (b + 1)).trans
      (congrArg (fun n ↦ n + sites.count (b + 1)) (filter_lt_succ_card sites b))
  unfold splitSymplecticRawContent
  rw [hf, Nat.cast_sub hc, Nat.cast_sub hd]
  push_cast
  ring

private theorem content_eq_raw_of_pos (sites : Multiset ℕ) (b : ℕ)
    (hb : 0 < splitSymplecticContent sites b) :
    splitSymplecticContent sites b = splitSymplecticRawContent sites b := by
  have hr : 0 < splitSymplecticRawContent sites b := by
    change 0 < max 0 (splitSymplecticRawContent sites b) at hb
    exact (lt_max_iff.mp hb).resolve_left (lt_irrefl 0)
  exact max_eq_right hr.le

/-- If two consecutive occurring sites have equal positive contents,
the next inward occurring site has at least that content. -/
theorem splitSymplecticContent_neighbor_inner_ge (sites : Multiset ℕ) (b : ℕ)
    (hb : 1 ≤ b) (hprev : b - 1 ∈ sites) (hhere : b ∈ sites) (hnext : b + 1 ∈ sites)
    (heq : splitSymplecticContent sites (b + 1) = splitSymplecticContent sites b)
    (hpos : 0 < splitSymplecticContent sites b) :
    splitSymplecticContent sites b ≤ splitSymplecticContent sites (b - 1) := by
  have hraw := content_eq_raw_of_pos sites b hpos
  have hraw' := content_eq_raw_of_pos sites (b + 1) (heq ▸ hpos)
  have he : splitSymplecticRawContent sites (b + 1) = splitSymplecticRawContent sites b :=
    hraw'.symm.trans (heq.trans hraw)
  have hrec := splitSymplecticRawContent_succ_difference sites b hhere hnext
  have hsum : sites.count b + sites.count (b + 1) = 2 := by
    have h : (sites.count b : ℝ) + sites.count (b + 1) = 2 := by rw [he] at hrec; linarith
    exact_mod_cast h
  have hcount : sites.count b = 1 := by
    have hc := Multiset.count_pos.mpr hhere
    have hd := Multiset.count_pos.mpr hnext
    omega
  have hs : b - 1 + 1 = b := Nat.sub_add_cancel hb
  have hinner := splitSymplecticRawContent_succ_difference sites (b - 1) hprev
    (by simpa only [hs] using hhere)
  rw [hs, hcount] at hinner
  have hc : (1 : ℝ) ≤ sites.count (b - 1) := by exact_mod_cast Multiset.count_pos.mpr hprev
  have hle : splitSymplecticRawContent sites b ≤ splitSymplecticRawContent sites (b - 1) := by
    norm_num at hinner
    linarith
  exact hraw.trans_le (hle.trans (le_max_right 0 _))

/-- At a missing intervening site, two endpoint multiplicities of at
least two make the inward content at least the outward content. -/
theorem splitSymplecticContent_double_inner_ge (sites : Multiset ℕ) (b : ℕ)
    (hb : 2 ≤ b) (hhere : 2 ≤ sites.count b) (hprev : 2 ≤ sites.count (b - 2))
    (hgap : sites.count (b - 1) = 0) :
    splitSymplecticContent sites b ≤ splitSymplecticContent sites (b - 2) := by
  have hs : b - 2 + 2 = b := Nat.sub_add_cancel hb
  have ht : b - 2 + 1 = b - 1 := by omega
  have hrec := splitSymplecticRawContent_add_two_difference sites (b - 2)
    (Multiset.count_pos.mp (by omega)) (by rw [hs]; exact Multiset.count_pos.mp (by omega))
  rw [hs, ht, hgap] at hrec
  have hc : (2 : ℝ) ≤ sites.count b := by exact_mod_cast hhere
  have hd : (2 : ℝ) ≤ sites.count (b - 2) := by exact_mod_cast hprev
  have hle : splitSymplecticRawContent sites b ≤ splitSymplecticRawContent sites (b - 2) := by
    norm_num at hrec
    linarith
  exact max_le_max le_rfl hle

theorem splitSymplecticContent_neighbor_inner_pos (sites : Multiset ℕ) (b : ℕ)
    (hb : 1 ≤ b) (hprev : b - 1 ∈ sites) (hhere : b ∈ sites) (hnext : b + 1 ∈ sites)
    (heq : splitSymplecticContent sites (b + 1) = splitSymplecticContent sites b)
    (hpos : 0 < splitSymplecticContent sites b) :
    0 < splitSymplecticContent sites (b - 1) :=
  hpos.trans_le (splitSymplecticContent_neighbor_inner_ge sites b hb hprev hhere hnext heq hpos)

theorem splitSymplecticContent_double_inner_pos (sites : Multiset ℕ) (b : ℕ)
    (hb : 2 ≤ b) (hhere : 2 ≤ sites.count b) (hprev : 2 ≤ sites.count (b - 2))
    (hgap : sites.count (b - 1) = 0) (hpos : 0 < splitSymplecticContent sites b) :
    0 < splitSymplecticContent sites (b - 2) :=
  hpos.trans_le (splitSymplecticContent_double_inner_ge sites b hb hhere hprev hgap)

end ClassicalFPP.SectionFour
