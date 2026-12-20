import ClassicalFPP.SectionSixContents

/-! The content formula on a common translated lattice, including genuine
half-integral orthogonal compact rows. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionSix

def realRawContent (S : Multiset ℝ) (κ B : ℝ) : ℝ :=
  B - κ - ((S.filter (· < B)).card : ℝ) - ((S.count B - 1 : ℕ) : ℝ) / 2

def translatedSites (S : Multiset ℕ) (t : ℝ) : Multiset ℝ := S.map (fun B : ℕ ↦ (B : ℝ) + t)

theorem realRawContent_translate (S : Multiset ℕ) (κ t : ℝ) (B : ℕ) :
    realRawContent (translatedSites S t) κ ((B : ℝ) + t) = rawContent S (κ - t) B := by
  have hf : Function.Injective (fun B : ℕ ↦ (B : ℝ) + t) := by
    intro i j hij
    exact_mod_cast (add_right_cancel hij)
  have hc : (translatedSites S t).count ((B : ℝ) + t) = S.count B :=
    Multiset.count_map_eq_count' _ S hf B
  have hl : ((translatedSites S t).filter (· < (B : ℝ) + t)).card =
      (S.filter (· < B)).card := by
    simp only [translatedSites, Multiset.filter_map, Multiset.card_map,
      Function.comp_apply, add_lt_add_iff_right, Nat.cast_lt]
  dsimp [realRawContent, rawContent]
  rw [hc, hl]
  ring

/-- The same finite content formula applies to real sites translated
by one half; the parity shift decreases by one half. -/
theorem half_integral_content (S : Multiset ℕ) (κ : ℝ) (B : ℕ) :
    max 0 (realRawContent (translatedSites S (1 / 2)) κ ((B : ℝ) + 1 / 2)) =
      content S (κ - 1 / 2) B := by
  rw [realRawContent_translate]
  rfl

def realSite {n : ℕ} (α : Fin n → ℝ) (ε : ℕ) (i : Fin n) : ℝ :=
  α i + 2 * ((n - (i.val + 1) : ℕ) : ℝ) + ε

theorem realSite_translate {n ε : ℕ} (α : Weight n) (t : ℝ) (i : Fin n) :
    realSite (fun j ↦ (α j : ℝ) + t) ε i = (site α ε i : ℝ) + t := by
  dsimp [realSite, site]
  push_cast
  ring

end ClassicalFPP.SectionSix
