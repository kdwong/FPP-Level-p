import ClassicalFPP.SectionFourContentBoundaryCounting

/-! The unique strict increase above a double site of content one half. -/

noncomputable section

namespace ClassicalFPP.SectionFour

private theorem raw_eq_content_of_pos (sites : Multiset ℕ) (b : ℕ)
    (hpos : 0 < splitSymplecticContent sites b) :
    splitSymplecticRawContent sites b = splitSymplecticContent sites b := by
  change 0 < max 0 (splitSymplecticRawContent sites b) at hpos
  exact (max_eq_right ((lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)).le).symm

/-- A strict increase above a double site of content one half forces
the multiplicities two, zero, one, and the next content equals one. -/
theorem splitSymplecticContent_rectangle_next (sites : Multiset ℕ) (b : ℕ)
    (hcount : 2 ≤ sites.count b) (hnext : b + 2 ∈ sites)
    (hhalf : splitSymplecticContent sites b = 1 / 2)
    (hgt : 1 / 2 < splitSymplecticContent sites (b + 2)) :
    sites.count b = 2 ∧ sites.count (b + 1) = 0 ∧ sites.count (b + 2) = 1 ∧
      splitSymplecticContent sites (b + 2) = 1 := by
  have hb : b ∈ sites := Multiset.count_pos.mp (by omega)
  have hraw := raw_eq_content_of_pos sites b (by rw [hhalf]; norm_num)
  have hraw' := raw_eq_content_of_pos sites (b + 2) (by linarith)
  have hrec := splitSymplecticRawContent_add_two_difference sites b hb hnext
  rw [hraw, hhalf, hraw'] at hrec
  have hc : (2 : ℝ) ≤ sites.count b := by exact_mod_cast hcount
  have hn : (1 : ℝ) ≤ sites.count (b + 2) := by
    exact_mod_cast Multiset.count_pos.mpr hnext
  have hm : (0 : ℝ) ≤ sites.count (b + 1) := Nat.cast_nonneg _
  have hmid : sites.count (b + 1) = 0 := by
    by_contra h
    have hp : (1 : ℝ) ≤ sites.count (b + 1) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    linarith
  have hsum : sites.count b + sites.count (b + 2) < 4 := by
    have hs : (sites.count b : ℝ) + sites.count (b + 2) < 4 := by linarith
    exact_mod_cast hs
  have hfirst : sites.count b = 2 := by have := Multiset.count_pos.mpr hnext; omega
  have hlast : sites.count (b + 2) = 1 := by have := Multiset.count_pos.mpr hnext; omega
  refine ⟨hfirst, hmid, hlast, ?_⟩
  rw [hfirst, hmid, hlast] at hrec
  norm_num at hrec
  linarith

end ClassicalFPP.SectionFour
