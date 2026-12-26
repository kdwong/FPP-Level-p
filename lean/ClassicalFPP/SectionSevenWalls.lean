import ClassicalFPP.SectionSevenContents
import ClassicalFPP.SectionSixObstruction

/-! Lowering an entry on the genuine lattice. The terminal change from
1/2 to -1/2 is allowed in even dimension. -/

noncomputable section
open ClassicalFPP.SectionSix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace ClassicalFPP.SectionSeven

variable {p q ε δ : ℕ} {α : Weight p} {β : Weight q} {i : Fin p}

/-- A lowering is obstructed at a terminal odd half or at a tie across
the boundary with the zero block. -/
structure Blocked (α : Weight p) (β : Weight q) (ε δ : ℕ) (i : Fin p) : Prop where
  positive : 0 < spinContent α β ε δ i
  wall : (i.val + 1 = p ∧ ε = 1 ∧ α i = 0) ∨
    ∃ j, i.val + 1 = j.val ∧ α i = α j ∧ spinContent α β ε δ j = 0

local notation "S" => sites α β ε δ
local notation "κ" => ((ε : ℝ) + δ) / 2 - 1 / 2

namespace Blocked

variable (H : Blocked α β ε δ i)
    (ha : Antitone α) (hb : Antitone β) (he : ε ≤ 1) (hd : δ ≤ 1)

include H ha hb hd in
theorem half : α i = 0 := by
  rcases H.wall with h | ⟨j, _, eq, hz⟩
  · exact h.2.2
  exact eq.trans ((spin_zero_iff ha hb hd j).mp hz).1

include H ha hb hd in
theorem location :
    2 * zeroLength β + δ ≤ site α ε i ∧ site α ε i + 2 ≤ 2 * zeroLength α + ε := by
  have hh := H.half ha hb hd
  have hz := (SectionFive.zero_iff_tail ha i).mp hh
  change p - zeroLength α ≤ i.val at hz
  have := i.isLt
  exact ⟨le_of_not_gt (fun h ↦ H.positive.ne' ((spin_zero_iff ha hb hd i).mpr ⟨hh, h⟩)),
    by unfold site; omega⟩

include H ha hb he hd in
theorem other_free (j : Fin q) : ¬ Blocked β α δ ε j := by
  intro H'
  obtain ⟨_, _⟩ := H.location ha hb hd
  obtain ⟨_, _⟩ := H'.location hb ha he
  omega

include H ha hb hd in
/-- At the terminal odd half the only possible positive contents
are 1 and 1/2. A double site forces mixed parity and content 1/2. -/
theorem terminal (ht : i.val + 1 = p) (hε : ε = 1) :
    site α ε i = 1 ∧ zeroLength β = 0 ∧
    (((S).count 1 = 1 ∧ spinContent α β ε δ i = 1 - (δ : ℝ) / 2) ∨
      (δ = 0 ∧ (S).count 1 = 2 ∧ spinContent α β ε δ i = 1 / 2)) := by
  subst ε
  have hα := H.half ha hb hd
  have hi : site α 1 i = 1 := by unfold site; omega
  have hs := (H.location ha hb hd).1
  have hv : zeroLength β = 0 := by omega
  have lower (j) : 1 ≤ β j := by
    have hz := SectionFive.zero_iff_tail hb j
    change β j = 0 ↔ q - zeroLength β ≤ j.val at hz
    omega
  have hf : ((sites α β 1 δ).filter (· < 1)) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro B hB
    rcases Multiset.mem_add.mp hB with a | b
    · obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp a
      unfold site; omega
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp b
    have := lower j
    unfold site; omega
  refine ⟨hi, hv, ?_⟩
  have cnt := row_count_at (ε := 1) ha i
  rw [hi] at cnt
  by_cases h : 1 ∈ rowSites β δ
  · right
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp h
    have hd₀ : δ = 0 := by have := lower j; unfold site at hj; omega
    have cnt' := row_count_at (ε := δ) hb j
    rw [hj] at cnt'
    have h₂ : (sites α β 1 δ).count 1 = 2 := by rw [sites, Multiset.count_add, cnt, cnt']
    refine ⟨hd₀, h₂, ?_⟩
    rw [spinContent, rowContent, hi, content, rawContent, hf, h₂]
    norm_num [hd₀]
  left
  have h₁ : (sites α β 1 δ).count 1 = 1 := by
    rw [sites, Multiset.count_add, cnt, Multiset.count_eq_zero.mpr h, add_zero]
  refine ⟨h₁, ?_⟩
  rw [spinContent, rowContent, hi, content, rawContent, hf, h₁]
  rcases (show δ = 0 ∨ δ = 1 by omega) with h | h <;> norm_num [h]

include H ha hb hd in
theorem minimal {B : ℕ} (hB : B ∈ (S)) (hp : 0 < content (S) (κ) B) : site α ε i ≤ B := by
  rcases H.wall with ⟨ht, hε, _⟩ | ⟨j, hj, hα, hz⟩
  · obtain ⟨hi, hv, _⟩ := H.terminal ha hb hd ht hε
    rw [hi]
    rcases Multiset.mem_add.mp hB with hu | hu
    · obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hu
      unfold site; omega
    obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hu
    have h := SectionFive.zero_iff_tail hb k
    change β k = 0 ↔ q - zeroLength β ≤ k.val at h
    unfold site
    omega
  have eq : site α ε i = site α ε j + 2 := by have := j.isLt; unfold site; omega
  by_contra! h
  rcases le_or_gt B (site α ε j) with hl | hl
  · exact hp.not_ge ((content_monotone_on_sites ha hb (κ) hB (site_mem_sites α β j) hl).trans_eq hz)
  have hs := content_row_gap (S) (κ) hB (site_mem_sites α β j) hl
  have heq : (B : ℝ) = site α ε j + 1 := by exact_mod_cast (show B = site α ε j + 1 by omega)
  unfold spinContent rowContent at hz
  linarith

include H ha hb hd in
theorem bound :
    spinContent α β ε δ i ≤ 1 ∧ (2 ≤ (S).count (site α ε i) → spinContent α β ε δ i ≤ 1 / 2) := by
  rcases H.wall with ⟨ht, hε, _⟩ | ⟨j, hj, hα, hz⟩
  · obtain ⟨hs, _, ⟨hc, h⟩ | ⟨_, hc, h⟩⟩ := H.terminal ha hb hd ht hε
    · rw [hs, hc, h]
      exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) δ], by omega⟩
    rw [h]
    norm_num
  have eq : site α ε i = site α ε j + 2 := by have := j.isLt; unfold site; omega
  have hg := rawContent_row_gap (S) (κ) (site_mem_sites α β i) (site_mem_sites α β j) (by omega)
  have h₁ : (1 : ℝ) ≤ (S).count (site α ε i) := by
    exact_mod_cast Multiset.count_pos.mpr (site_mem_sites α β i)
  have h₂ : (1 : ℝ) ≤ (S).count (site α ε j) := by
    exact_mod_cast Multiset.count_pos.mpr (site_mem_sites α β j)
  have heq : (site α ε i : ℝ) = site α ε j + 2 := by exact_mod_cast eq
  have hp := H.positive
  unfold spinContent rowContent content at hp hz ⊢
  rw [max_eq_right ((lt_max_iff.mp hp).resolve_left (lt_irrefl _)).le]
  have h₀ := (le_max_right _ _).trans hz.le
  refine ⟨by linarith, fun hh ↦ ?_⟩
  have hh' : (2 : ℝ) ≤ (S).count (site α ε i) := by exact_mod_cast hh
  linarith

end Blocked
end ClassicalFPP.SectionSeven
