import ClassicalFPP.SectionEightFolding
import ClassicalFPP.SectionFourFoldedReversalSites
import ClassicalFPP.SectionFourSiteContentRestriction

/-! Common translation of unitary contents, with multiplicities retained. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight
open SectionFour
variable {p q : ℕ} (m : Fin (p+q) → ℤ) (δ : ℤ)

namespace Sites
variable {ι : Type*} [Fintype ι] (S : Sites ι)

/-- The actual multiset after the common half-determinant twist. -/
def translatedSites (S : Sites ι) (δ : ℤ) : Multiset ℝ :=
  Finset.univ.val.map fun i ↦ (S.radius i : ℝ) / 2 - δ/2

theorem shifted_count (i : ι) :
    (S.translatedSites δ).count ((S.radius i : ℝ) / 2 - δ / 2) = (S.tie i).card := by
  rw [translatedSites, Multiset.count_eq_card_filter_eq,Multiset.filter_map,Multiset.card_map]
  change (Finset.univ.filter (fun j ↦ (S.radius i : ℝ) / 2 - δ / 2 =
    (S.radius j : ℝ) / 2 - δ / 2)).card = _
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_tie]
  constructor
  · intro h
    exact_mod_cast (by linarith : (S.radius j : ℝ) = S.radius i)
  intro h
  rw [h]

theorem shifted_below (i : ι) :
    ((S.translatedSites δ).filter (· < (S.radius i : ℝ) / 2 - δ / 2)).card = (S.below i).card := by
  rw [translatedSites,Multiset.filter_map,Multiset.card_map]
  change (Finset.univ.filter (fun j ↦ (S.radius j : ℝ) / 2 - δ / 2 <
    (S.radius i : ℝ) / 2 - δ / 2)).card = _
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_below]
  constructor
  · intro h
    exact_mod_cast (by linarith : (S.radius j : ℝ) < S.radius i)
  intro h
  have : (S.radius j : ℝ) < S.radius i := by exact_mod_cast h
  linarith

/-- The untruncated convention of Section 4 contributes a further $-1$.
The usual unitary normalization restores $(n+1)/2$. -/
theorem unitary_translation (i : ι) :
    unitarySiteContent (S.translatedSites δ) ((S.radius i : ℝ) / 2 - δ / 2) +
        ((Fintype.card ι : ℝ) + 1) / 2 =
      S.content i + ((Fintype.card ι : ℝ) - 1) / 2 - δ / 2 := by
  rw [unitarySiteContent,S.shifted_below,S.shifted_count,S.content_formula,
    Nat.cast_sub (S.tie_bounds i).1]
  push_cast
  linarith

end Sites

variable {m} (hm : Antitone m) (hp : ∀ i j, m i % 2 = m j % 2)
  (hc : ∀ i, 0 < (Sites.ofWeight m hm hp).val i ↔ i.val < p)

include hc in
theorem shifted_folded :
    unitaryShiftedSites (folded m δ) = (Sites.ofWeight m hm hp).translatedSites δ := by
  unfold Sites.translatedSites
  rw [foldedIndex_multiset_map,unitaryShiftedSites]
  have ht := funext (folded_top δ hm hp hc)
  have hb := funext (folded_bottom δ hm hp hc)
  rw [ht,hb]

include hc in
theorem folded_translation (i : Fin (p+q)) :
    unitarySiteContent (unitaryShiftedSites (folded m δ))
        (((Sites.ofWeight m hm hp).radius i : ℝ) / 2 - δ/2) +
        ((p : ℝ) + q + 1) / 2 =
      (Sites.ofWeight m hm hp).content i + ((p : ℝ) + q - 1) / 2 - δ/2 := by
  rw [shifted_folded δ hm hp hc]
  simpa only [Fintype.card_fin,Nat.cast_add] using (Sites.ofWeight m hm hp).unitary_translation δ i

end ClassicalFPP.SectionEight
