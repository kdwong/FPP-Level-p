import ClassicalFPP.SectionFiveExterior

/-! Complete content blocks at the canonical quaternionic residual cutoff. -/

noncomputable section
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

/-- Every exterior content is greater than one; hence every site of
content at most one belongs to the residual datum. -/
theorem original_exterior_content_gt_one {p q B : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (hab : zeroLength β ≤ zeroLength α)
    (hB : B ∈ prefixSites α (zeroLength α) + prefixSites β (retainedRank β (zeroLength α))) :
    1 < content (sites α β) B := by
  let a := zeroLength α
  let s := retainedRank β a
  have hs : s ≤ q := (retainedRank_bounds hβ hab).2.2
  have hsa : s ≤ a := (retainedRank_bounds hβ hab).2.1
  let exterior := prefixSites α a + prefixSites β s
  let retained := rowSites (0 : Weight a) + rowSites (tailWeight β hs)
  have hp : sites α β = retained + exterior := by
    dsimp only [retained, exterior, a]
    rw [sites, rowSites_split α (zeroLength_le α), rowSites_split β hs, zero_tailWeight hα]
    ac_rfl
  have hex : ∃ x, x ∈ exterior := ⟨B, hB⟩
  let C := Nat.find hex
  have hC : C ∈ exterior := Nat.find_spec hex
  have hmin : ∀ x ∈ exterior, C ≤ x := fun x hx ↦ Nat.find_min' hex hx
  have hbound : 2 * a + 2 ≤ C := original_exterior_lower hα hβ hC
  have hlo : ∀ x ∈ retained, x < C := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
      have := i.isLt
      dsimp [site]
      omega
    · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
      rw [tailWeight_site]
      exact ((retained_iff_tail hβ a _).mpr (by change q - s ≤ q - s + i.val; omega)).trans_le hbound
  have hfilter : (sites α β).filter (· < C) = retained := by
    rw [hp, Multiset.filter_add, Multiset.filter_eq_self.mpr hlo,
      Multiset.filter_eq_nil.mpr (fun x hx ↦ not_lt_of_ge (hmin x hx)), add_zero]
  have hcard : retained.card = a + s := by simp [retained, rowSites, s, a]
  have hcount : (sites α β).count C = exterior.count C := by
    rw [hp, Multiset.count_add, Multiset.count_eq_zero.mpr (fun hc ↦ lt_irrefl C (hlo C hc)), zero_add]
  have hcount₂ : exterior.count C ≤ 2 := by
    have h₁ : (prefixSites α a).count C ≤ 1 := prefixSites_count_le_one hα (zeroLength_le α) C
    have h₂ : (prefixSites β s).count C ≤ 1 := prefixSites_count_le_one hβ hs C
    dsimp [exterior]
    rw [Multiset.count_add]
    omega
  have hraw : content (sites α β) C = (C : ℝ) - 1 - (a + s) -
      (((exterior.count C - 1 : ℕ) : ℝ)) / 2 := by
    rw [content, hfilter, hcard, hcount, Nat.cast_add]
  have hfirst : 1 < content (sites α β) C := by
    by_cases hc : C = 2 * a + 2
    · have hn := original_near_boundary hα hβ hab (hc ▸ hC)
      have hcs : exterior.count C = 1 := by simpa only [hc] using hn.1
      have hsa' : (s : ℝ) + 1 ≤ a := by exact_mod_cast (show s + 1 ≤ a from hn.2.2)
      have hc' : (C : ℝ) = 2 * a + 2 := by exact_mod_cast hc
      rw [hraw, hcs]
      norm_num
      linarith only [hsa', hc']
    · have hc' : 2 * (a : ℝ) + 3 ≤ C := by exact_mod_cast (show 2 * a + 3 ≤ C by omega)
      have hs' : (s : ℝ) ≤ a := by exact_mod_cast hsa
      have hct : (((exterior.count C - 1 : ℕ) : ℝ)) ≤ 1 := by
        exact_mod_cast (show exterior.count C - 1 ≤ 1 by omega)
      rw [hraw]
      linarith only [hc', hs', hct]
  exact hfirst.trans_le (content_monotone_on_sites hα hβ
    (original_exterior_mem_sites hβ hab hC) (original_exterior_mem_sites hβ hab hB) (hmin B hB))

/-- Retained and exterior contents are strictly separated for the original
weight, including the common zero-tail sites. -/
theorem original_retained_content_lt {p q A B : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (hab : zeroLength β ≤ zeroLength α)
    (hA : A ∈ sites α β) (hcut : A ≤ 2 * zeroLength α + 1)
    (hB : B ∈ prefixSites α (zeroLength α) + prefixSites β (retainedRank β (zeroLength α))) :
    content (sites α β) A < content (sites α β) B := by
  let a := zeroLength α
  let b := zeroLength β
  let s := retainedRank β a
  have hs : s ≤ q := (retainedRank_bounds hβ hab).2.2
  have hb : b ≤ s := (retainedRank_bounds hβ hab).1
  have hba : b ≤ a := hab
  have hsa : s ≤ a := (retainedRank_bounds hβ hab).2.1
  let k := fun i ↦ β (positiveIndex hs hb i)
  let r := fun i ↦ i.val + 1 + k i / 2
  let e := fun i ↦ k i % 2
  have hshape : sites α β = residualSites b (a - b) r e (prefixSites α a + prefixSites β s) :=
    original_residual_sites hα hβ hab
  have hp (i : Fin (s - b)) (d : ℕ) (hd : d ≤ e i) :
      splitSymplecticContent (sites α β) (2 * b + 2 * r i + d) = ((k i : ℝ) + 1) / 2 :=
    (original_residual_contents hα hβ hab).1 i d hd
  have hu : ∃ E : Fin (a - s) ≃o ↥(Finset.Icc 1 (a - b) \ Finset.univ.image r),
      ∀ j, splitSymplecticContent (sites α β) (2 * b + 2 * (E j).val) = (j.val : ℝ) + 1 :=
    (original_residual_contents hα hβ hab).2
  have hg : (∀ i : Fin (s - b), ((k i : ℝ) + 1) / 2 < splitSymplecticContent (sites α β) B) ∧
      (a : ℝ) - s < splitSymplecticContent (sites α β) B := original_exterior_gap hα hβ hab hB
  have hAmem := hA
  rw [← splitContent_eq_content hα hβ hA,
    ← splitContent_eq_content hα hβ (original_exterior_mem_sites hβ hab hB)]
  rw [hshape] at hA
  rcases Multiset.mem_add.mp hA with hA | hA
  · rcases Multiset.mem_add.mp hA with hA | hA
    · rcases Multiset.mem_add.mp hA with hA | hA
      · have hz : A ∈ tailSites b := by simpa only [Multiset.mem_add, or_self] using hA
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
        rw [splitContent_eq_content hα hβ hAmem,
          paired_zero_content hα hβ (by omega) (by have := i.isLt; omega) (by have := i.isLt; omega),
          splitContent_eq_content hα hβ (original_exterior_mem_sites hβ hab hB)]
        linarith [original_exterior_content_gt_one hα hβ hab hB]
      · obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hA
        by_cases hpaired : ∃ i, r i = j.val + 1
        · obtain ⟨i, hi⟩ := hpaired
          have heq := hp i 0 (Nat.zero_le _)
          simp only [hi, Nat.add_zero] at heq
          rw [heq]
          exact hg.1 i
        · obtain ⟨E, hE⟩ := hu
          have hj : j.val + 1 ∈ Finset.Icc 1 (a - b) \ Finset.univ.image r := by
            apply Finset.mem_sdiff.mpr
            refine ⟨Finset.mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩, ?_⟩
            intro h
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
            exact hpaired ⟨i, hi⟩
          obtain ⟨t, ht⟩ := E.surjective ⟨j.val + 1, hj⟩
          have htval : (E t).val = j.val + 1 := congrArg Subtype.val ht
          have heq := hE t
          rw [htval] at heq
          rw [heq]
          have htbound : (t.val : ℝ) + 1 ≤ (a : ℝ) - s := by
            have hh : ((t.val + 1 : ℕ) : ℝ) ≤ ((a - s : ℕ) : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt t.isLt
            simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hsa] using hh
          exact htbound.trans_lt hg.2
    · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hA
      rw [hp i (e i) le_rfl]
      exact hg.1 i
  · have hext : 2 * a + 2 ≤ A := original_exterior_lower hα hβ hA
    omega

theorem original_high_site_mem_exterior {p q B : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (hab : zeroLength β ≤ zeroLength α)
    (hB : B ∈ sites α β) (hhigh : 2 * zeroLength α + 1 < B) :
    B ∈ prefixSites α (zeroLength α) + prefixSites β (retainedRank β (zeroLength α)) := by
  rcases Multiset.mem_add.mp hB with hB | hB
  · rw [rowSites_split α (zeroLength_le α), zero_tailWeight hα, zero_rowSites] at hB
    rcases Multiset.mem_add.mp hB with hB | hB
    · exact Multiset.mem_add.mpr (Or.inl hB)
    · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hB
      have := i.isLt
      omega
  · have hs := (retainedRank_bounds hβ hab).2.2
    rw [rowSites_split β hs] at hB
    rcases Multiset.mem_add.mp hB with hB | hB
    · exact Multiset.mem_add.mpr (Or.inr hB)
    · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hB
      have hc := (retained_iff_tail hβ (zeroLength α) (tailIndex hs i)).mpr (by dsimp [tailIndex]; omega)
      rw [← tailWeight_site β hs i] at hc
      omega

/-- Equality of contents cannot cross the canonical residual cutoff. -/
theorem complete_content_blocks {p q A B : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (hab : zeroLength β ≤ zeroLength α)
    (hA : A ∈ sites α β) (hcut : A ≤ 2 * zeroLength α + 1) (hB : B ∈ sites α β)
    (he : content (sites α β) A = content (sites α β) B) : B ≤ 2 * zeroLength α + 1 := by
  by_contra hn
  have hlt := original_retained_content_lt hα hβ hab hA hcut
    (original_high_site_mem_exterior hα hβ hab hB (lt_of_not_ge hn))
  rw [he] at hlt
  exact lt_irrefl _ hlt

theorem content_le_one_retained {p q B : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (hab : zeroLength β ≤ zeroLength α)
    (hB : B ∈ sites α β) (hc : content (sites α β) B ≤ 1) : B ≤ 2 * zeroLength α + 1 := by
  by_contra hn
  exact (not_lt_of_ge hc) (original_exterior_content_gt_one hα hβ hab
    (original_high_site_mem_exterior hα hβ hab hB (lt_of_not_ge hn)))

end ClassicalFPP.SectionFive
