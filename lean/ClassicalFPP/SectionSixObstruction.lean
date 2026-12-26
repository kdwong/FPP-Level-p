import ClassicalFPP.SectionSixContentBoundaries

/-! Lowering a positive coordinate at the interface with the zero block. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionSix
variable {p q ε δ : ℕ} {α : Weight p} {β : Weight q} {i : Fin p}

def LowerFree (α : Weight p) (i : Fin p) : Prop :=
  0 < α i ∧ ∀ j, i < j → α j < α i

/-- The two possible obstructions at the lower end of a positive row.
The indices in each pair of adjacent positions are in decreasing site order. -/
def LowerObstruction (α : Weight p) (β : Weight q) (ε δ : ℕ) (i : Fin p) : Prop :=
  0 < rowContent α β ε δ 0 i ∧
    ((i.val + 1 = p ∧ α i = 0) ∨
      ∃ j : Fin p, i.val + 1 = j.val ∧ α i = α j ∧ rowContent α β ε δ 0 j = 0)

theorem lower_free_of_positive (hα : Antitone α) (hi : 0 < rowContent α β ε δ 0 i)
    (hs : ∀ j, i < j → 0 < rowContent α β ε δ 0 j → α j < α i)
    (hn : ¬ LowerObstruction α β ε δ i) : LowerFree α i := by
  by_cases he : i.val + 1 = p
  · exact ⟨Nat.pos_of_ne_zero fun hz ↦ hn ⟨hi, .inl ⟨he, hz⟩⟩, fun j hj ↦ by omega⟩
  let j : Fin p := ⟨i.val + 1, by omega⟩
  have hij : i < j := Fin.lt_def.mpr (Nat.lt_succ_self _)
  have key : α j < α i := by
    by_cases hp : 0 < rowContent α β ε δ 0 j
    · exact hs j hij hp
    have hz : rowContent α β ε δ 0 j = 0 :=
      (le_of_not_gt hp).antisymm (content_nonneg _ _ _)
    exact (hα hij.le).lt_of_ne fun h ↦ hn ⟨hi, .inr ⟨j, rfl, h.symm, hz⟩⟩
  exact ⟨Nat.zero_lt_of_lt key, fun k hk ↦ (hα (show j ≤ k from
    Fin.le_def.mpr (Nat.succ_le_of_lt hk))).trans_lt key⟩

local notation "S" => sites α β ε δ
local notation "κ" => ((ε : ℝ) + δ) / 2

theorem LowerObstruction.site_cases (h : LowerObstruction α β ε δ i) (hε : ε ≤ 1) :
    (site α ε i = 1 ∧ ε = 1 ∧ δ = 0 ∧ (S).count 1 = 1 ∧
      rowContent α β ε δ 0 i = 1 / 2) ∨
    ∃ j : Fin p, site α ε i = site α ε j + 2 ∧ rowContent α β ε δ 0 j = 0 := by
  rcases h with ⟨hp, ⟨hi, hz⟩ | ⟨j, hij, he, hj⟩⟩
  · left
    have hu : site α ε i = ε := by unfold site; omega
    simp only [rowContent, sub_zero, hu] at hp ⊢
    have h₁ : ε = 1 := by
      by_contra he
      have h₀ : ε = 0 := by omega
      rw [h₀, content_zero _ (by positivity)] at hp
      exact lt_irrefl _ hp
    have hm := site_mem_sites (ε := ε) (δ := δ) α β i
    rw [hu] at hm
    have hc : 1 ≤ (S).count ε := Multiset.count_pos.mpr hm
    have hr : 0 < rawContent (S) (κ) ε := (lt_max_iff.mp hp).resolve_left (lt_irrefl _)
    unfold rawContent at hr
    have he : (ε : ℝ) = 1 := by exact_mod_cast h₁
    have ht : (((S).filter (· < ε)).card : ℝ) * 2 + δ + ((S).count ε - 1 : ℕ) < 1 := by
      linarith
    have ht' : ((S).filter (· < ε)).card * 2 + δ + ((S).count ε - 1) < 1 := by
      exact_mod_cast ht
    have hc' : (S).count ε = 1 := by omega
    have hf : ((S).filter (· < ε)).card = 0 := by omega
    have hd : δ = 0 := by omega
    refine ⟨h₁, h₁, hd, (congrArg (fun t ↦ (S).count t) h₁.symm).trans hc', ?_⟩
    unfold content rawContent
    rw [hc', hf, he, hd]
    norm_num
  right
  exact ⟨j, by unfold site; omega, hj⟩

/-- A blocked site is the smallest of all positive sites, even when the
two compact rows have different parities. -/
theorem LowerObstruction.minimal (h : LowerObstruction α β ε δ i) (hε : ε ≤ 1)
    (hα : Antitone α) (hβ : Antitone β) {B : ℕ} (hB : B ∈ (S))
    (hp : 0 < content (S) (κ) B) : site α ε i ≤ B := by
  by_contra! hb
  rcases h.site_cases hε with ⟨he, _⟩ | ⟨j, he, hz⟩
  · rw [show B = 0 by omega, content_zero _ (by positivity)] at hp
    exact lt_irrefl _ hp
  simp only [rowContent, sub_zero] at hz
  rcases le_or_gt B (site α ε j) with hbj | hbj
  · exact hp.not_ge ((content_monotone_on_sites hα hβ (κ) hB (site_mem_sites α β j) hbj).trans_eq hz)
  have hg := content_row_gap (S) (κ) hB (site_mem_sites α β j) hbj
  have hx : (B : ℝ) = site α ε j + 1 := by
    exact_mod_cast (show B = site α ε j + 1 by omega)
  linarith

theorem LowerObstruction.bound (h : LowerObstruction α β ε δ i) (hε : ε ≤ 1) :
    rowContent α β ε δ 0 i ≤ 1 ∧
    (2 ≤ (S).count (site α ε i) →
      rowContent α β ε δ 0 i ≤ 1 / 2 ∧ (S).count (site α ε i - 2) = 1) := by
  rcases h.site_cases hε with ⟨he, _, _, h₁, hp⟩ | ⟨j, he, hz⟩
  · rw [he, h₁, hp]
    norm_num
  have hu := h.1
  simp only [rowContent, sub_zero, content] at hu hz ⊢
  have hpos := (lt_max_iff.mp hu).resolve_left (lt_irrefl _)
  rw [max_eq_right hpos.le]
  have hlo := (le_max_right _ _).trans hz.le
  have hg := rawContent_row_gap (S) (κ) (site_mem_sites α β i) (site_mem_sites α β j)
    (by omega)
  have hc : (site α ε i : ℝ) = site α ε j + 2 := by exact_mod_cast he
  have hi : (1 : ℝ) ≤ (S).count (site α ε i) := by
    exact_mod_cast Multiset.count_pos.mpr (site_mem_sites α β i)
  have hj : (1 : ℝ) ≤ (S).count (site α ε j) := by
    exact_mod_cast Multiset.count_pos.mpr (site_mem_sites α β j)
  refine ⟨by linarith, fun ht ↦ ?_⟩
  have ht' : (2 : ℝ) ≤ (S).count (site α ε i) := by exact_mod_cast ht
  refine ⟨by linarith, ?_⟩
  rw [he, Nat.add_sub_cancel]
  have hlt : ((S).count (site α ε j) : ℝ) < 2 := by linarith
  have hlt' : (S).count (site α ε j) < 2 := by exact_mod_cast hlt
  have hj' : 1 ≤ (S).count (site α ε j) := by exact_mod_cast hj
  omega

theorem double_site_count {j : Fin q} (he : site α ε i = site β δ j) :
    2 ≤ (S).count (site α ε i) := by
  have hi : site α ε i ∈ rowSites α ε := Multiset.mem_map.mpr
    ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩
  have hj : site α ε i ∈ rowSites β δ := Multiset.mem_map.mpr
    ⟨j, Finset.mem_val.mpr (Finset.mem_univ j), he.symm⟩
  rw [sites, Multiset.count_add]
  exact Nat.add_le_add (Multiset.count_pos.mpr hi) (Multiset.count_pos.mpr hj)

/-- At most one row can obstruct lowering. If both did, the lowest
positive site and the site two steps below it would both be double. -/
theorem LowerObstruction.other_free (h : LowerObstruction α β ε δ i)
    (hε : ε ≤ 1) (hδ : δ ≤ 1) (hα : Antitone α) (hβ : Antitone β)
    (j : Fin q) : ¬ LowerObstruction β α δ ε j := by
  intro g
  have he : site α ε i = site β δ j := by
    have hi := h.1
    have hj := g.1
    rw [rowContent_swap α β ε δ, sub_zero] at hj
    rw [rowContent_swap β α δ ε, sub_zero] at hi
    exact le_antisymm (h.minimal hε hα hβ
      (Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr
        ⟨j, Finset.mem_val.mpr (Finset.mem_univ j), rfl⟩))) hj)
      (g.minimal hδ hβ hα
        (Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr
          ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩))) hi)
  have h₂ := double_site_count he
  have hu := ((h.bound hε).2 h₂).2
  rcases h.site_cases hε with ⟨hs, _, _, hc, _⟩ | ⟨a, ha, _⟩
  · rw [hs, hc] at h₂; omega
  rcases g.site_cases hδ with ⟨hs, _, _, hc, _⟩ | ⟨b, hb, _⟩
  · rw [he, hs, sites_swap, hc] at h₂; omega
  rw [ha, Nat.add_sub_cancel] at hu
  have hlow := double_site_count (show site α ε a = site β δ b by omega)
  omega

end ClassicalFPP.SectionSix
