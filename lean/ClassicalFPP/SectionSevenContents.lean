import ClassicalFPP.SectionSixContentBoundaries

/-! Half-integral rows in Section 7. A natural entry n denotes n+1/2.
All site indices in this file have the common translation 1/2 removed. -/

noncomputable section
open ClassicalFPP.SectionSix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionSeven

variable {p q ε δ : ℕ} {α : Weight p} {β : Weight q}

abbrev spinContent (α : Weight p) (β : Weight q) (ε δ : ℕ) :=
  rowContent α β ε δ (1 / 2)

theorem row_count_at (ha : Antitone α) (i : Fin p) :
    (rowSites α ε).count (site α ε i) = 1 := by
  have hm : site α ε i ∈ rowSites α ε :=
    Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩
  exact (row_count_le_one ha _).antisymm (Multiset.one_le_count_iff_mem.mpr hm)

/-- Above the half-spin string there is a strict loss of at least one in
the doubled occupancy count. Equality below that point is the zero-tail
count of Section 6. -/
theorem above_tail_count (ha : Antitone α) {B : ℕ} (hB : 2 * zeroLength α + ε ≤ B) :
    2 * ((rowSites α ε).filter (· < B)).card + (rowSites α ε).count B + ε ≤ B := by
  by_cases hb : B ∈ rowSites α ε
  · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hb
    rw [row_count_at ha i, row_below_at_index ha i]
    have hz := SectionFive.zero_iff_tail ha i
    change α i = 0 ↔ p - zeroLength α ≤ i.val at hz
    have := i.isLt
    unfold site at *
    omega
  rw [Multiset.count_eq_zero.mpr hb, add_zero]
  have he : 2 * (B / 2) + B % 2 = B := by omega
  have ht := (retainedRank_bounds (u := B / 2) (ε := B % 2) (δ := ε) ha
    (hB.trans_eq he.symm)).2.1
  rw [he, retainedRank, he] at ht
  rw [rowSites, Multiset.filter_map, Multiset.card_map]
  exact ht

/-- Exactly the half-spin entries below the end of the opposite
half-spin string have zero content. -/
theorem spin_zero_iff (ha : Antitone α) (hb : Antitone β) (hd : δ ≤ 1) (i : Fin p) :
    spinContent α β ε δ i = 0 ↔ α i = 0 ∧ site α ε i < 2 * zeroLength β + δ := by
  rw [spinContent, rowContent_swap β α, content, rawContent_twist]
  by_cases h : site α ε i < 2 * zeroLength β + δ
  · rw [retained_second_rawContent hb ha hd i h, and_iff_left h, max_eq_left_iff]
    have eq : ((α i : ℝ) - 1) / 2 + 1 / 2 = (α i : ℝ) / 2 := by ring
    rw [eq, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    simp
  have ht := above_tail_count (B := site α ε i) (ε := δ) hb (le_of_not_gt h)
  have htr : (2 : ℝ) * ((rowSites β δ).filter (· < site α ε i)).card +
      (rowSites β δ).count (site α ε i) + δ ≤ (site α ε i : ℝ) := by exact_mod_cast ht
  have hs : (site α ε i : ℝ) = (α i : ℝ) + 2 * (p - (i.val + 1) : ℕ) + ε := by
    simp [site]
  have hp : 0 < rawContent (sites β α δ ε) (((δ : ℝ) + ε) / 2) (site α ε i) + 1 / 2 := by
    simp only [rawContent, sites, Multiset.filter_add, Multiset.card_add, Multiset.count_add,
      row_below_at_index ha, row_count_at ha, Nat.add_sub_cancel, Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) (α i)]
  simp only [h, and_false, iff_false]
  exact (hp.trans_le (le_max_right _ _)).ne'

/-- Number of sites in the first compact row belonging to the zero block. -/
def zeroRank (α : Weight p) (β : Weight q) (ε δ : ℕ) :=
  min (zeroLength α) (zeroLength β + (δ - ε))

theorem zero_iff_tail (ha : Antitone α) (hb : Antitone β)
    (he : ε ≤ 1) (hd : δ ≤ 1) (i : Fin p) :
    spinContent α β ε δ i = 0 ↔ p - zeroRank α β ε δ ≤ i.val := by
  rw [spin_zero_iff ha hb hd, zeroRank]
  have hz := SectionFive.zero_iff_tail ha i
  change α i = 0 ↔ p - zeroLength α ≤ i.val at hz
  have := i.isLt
  unfold site
  omega

theorem zeroRank_eq_card (ha : Antitone α) (hb : Antitone β)
    (he : ε ≤ 1) (hd : δ ≤ 1) :
    (Finset.univ.filter fun i ↦ spinContent α β ε δ i = 0).card = zeroRank α β ε δ := by
  have hz : zeroRank α β ε δ ≤ p :=
    le_trans (min_le_left _ _) (SectionFive.zeroLength_le α)
  have eq : (Finset.univ.filter fun i ↦ spinContent α β ε δ i = 0) =
      Finset.univ.image (tailIndex hz) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, zero_iff_tail ha hb he hd]
    constructor
    · intro hi
      refine ⟨⟨i.val - (p - zeroRank α β ε δ), by omega⟩, Fin.ext ?_⟩
      simp only [tailIndex, SectionFive.tailIndex]
      omega
    rintro ⟨j, rfl⟩
    simp [tailIndex, SectionFive.tailIndex]
  rw [eq, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j hij
  have := congrArg Fin.val hij
  simp only [tailIndex, SectionFive.tailIndex, Nat.add_left_cancel_iff] at this
  exact Fin.ext this

/-- The mixed-parity rows in the table of Proposition 7.2, including
the empty case u=0. -/
theorem mixed_zero_signature (α : Weight p) (β : Weight q) :
    let u := zeroLength α
    let v := zeroLength β
    (2 * zeroRank α β 0 1, 2 * zeroRank β α 1 0 + 1) =
      if v < u then (2 * v + 2, 2 * v + 1) else (2 * u, 2 * u + 1) := by
  dsimp [zeroRank]
  split <;> exact Prod.ext (by simp; omega) (by simp; omega)

/-- In equal parity the retained signature is split, including the empty
even factor and the odd split torus of rank one. -/
theorem equal_zero_signature (α : Weight p) (β : Weight q) (ε : ℕ) :
    let n := 2 * min (zeroLength α) (zeroLength β) + ε
    (2 * zeroRank α β ε ε + ε, 2 * zeroRank β α ε ε + ε) = (n, n) := by
  simp [zeroRank, min_comm]

/-- With positive contents in the mixed case the even row has no half
entry. This is the cutoff used in Lemma 7.3. -/
theorem even_no_half (ha : Antitone α) (hb : Antitone β)
    (hp : ∀ i, 0 < spinContent α β 0 1 i) : zeroLength α = 0 := by
  by_contra hn
  have hl : zeroLength α ≤ p := SectionFive.zeroLength_le _
  let i : Fin p := ⟨p - 1, by omega⟩
  exact (hp i).ne' ((zero_iff_tail ha hb (by decide) (by decide) i).mpr (by
    dsimp [zeroRank, i]; omega))

end ClassicalFPP.SectionSeven
