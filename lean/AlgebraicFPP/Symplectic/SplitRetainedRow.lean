import ClassicalFPP.SectionFourZeroFibreCompactParameter
import ClassicalFPP.SectionFourSiteContentComplement

/-! The compact row on the zero summand of a coarser grading. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (μ : Fin n → ℤ) (F : ℝ → ℝ)
local notation "c" => F ∘ signedContent μ
local notation "r" => (contentLevelIndexSet c 0).card
local notation "e" => contentLevelIndex c 0

/-- Subtract the signed number of exterior axes from each retained entry. -/
def retainedRow (i : Fin r) : ℤ :=
  μ ((e) i) - ((contentAboveCount c 0 : ℤ) - contentBelowCount c 0)

local notation "ν" => retainedRow μ F
variable (hμ : Antitone μ) (hm : Monotone F) (ho : ∀ x, F (-x) = -F x)

include hμ in
theorem retainedRow_antitone : Antitone ν :=
  fun _ _ hij ↦ sub_le_sub_right (hμ ((e).monotone hij)) _

include hμ hm in
theorem retainedRow_site (i : Fin r) : site ν i = site μ ((e) i) := by
  have ht : Antitone c := fun _ _ hij ↦ hm (signedContent_antitone μ hμ hij)
  have hp := antitone_real_level_position c ht 0 i
  have hc := contentLevel_zero_card_partition c
  dsimp only [site, retainedRow]
  rw [hp]
  omega

theorem level_zero_enumeration {m : ℕ} (u : Fin m → ℝ) :
    Finset.univ.val.map (contentLevelIndex u 0) = (contentLevelIndexSet u 0).val := by
  simpa only [contentLevelIndex, Finset.map_val, RelEmbedding.coe_toEmbedding] using congrArg Finset.val
    (Finset.map_orderEmbOfFin_univ (contentLevelIndexSet u 0) rfl)

include hμ hm in
theorem retainedRow_absoluteSites :
    absoluteSites ν = (contentLevelIndexSet c 0).val.map (fun i ↦ (site μ i).natAbs) := by
  simp only [absoluteSites, retainedRow_site μ F hμ hm]
  change Finset.univ.val.map ((fun i ↦ (site μ i).natAbs) ∘ (e)) = _
  rw [← Multiset.map_map, level_zero_enumeration]

include hμ hm ho in
theorem retainedRow_separation (i j : Fin n) (hi : (c) i = 0) (hj : (c) j ≠ 0) :
    (site μ i).natAbs < (site μ j).natAbs := by
  by_contra hn
  have h := absoluteContent_monotone μ hμ j i (le_of_not_gt hn)
  rw [← abs_signedContent, ← abs_signedContent] at h
  have ht := hm h
  rw [← oddMonotone_abs F hm ho, ← oddMonotone_abs F hm ho] at ht
  change |(c) j| ≤ |(c) i| at ht
  rw [hi, abs_zero] at ht
  exact (abs_pos.mpr hj).not_ge ht

include hμ hm ho in
/-- The retained coordinates have the same signed contents as before
the cut, including the coordinates of zero content. -/
theorem retainedRow_content : signedContent ν = signedContent μ ∘ (e) := by
  let inside := (contentLevelIndexSet c 0).val.map (fun i ↦ (site μ i).natAbs)
  let outside := (Finset.univ.filter (fun i ↦ (c) i ≠ 0)).val.map
    (fun i ↦ (site μ i).natAbs)
  have hfull : inside + outside = absoluteSites μ := by
    change ((Finset.univ.val.filter (fun i ↦ (c) i = 0)).map
        (fun i ↦ (site μ i).natAbs)) +
      ((Finset.univ.val.filter (fun i ↦ ¬ (c) i = 0)).map
        (fun i ↦ (site μ i).natAbs)) = _
    rw [← Multiset.map_add, Multiset.filter_add_not]
    rfl
  funext i
  let j := (e) i
  have hsep (x : ℕ) (hx : x ∈ outside) : (site μ j).natAbs < x := by
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hx
    exact retainedRow_separation μ F hμ hm ho j k (contentLevelIndex_level c 0 i)
      (Finset.mem_filter.mp (Finset.mem_val.mp hk)).2
  rw [signedContent, retainedRow_site μ F hμ hm, retainedRow_absoluteSites μ F hμ hm]
  change (Int.sign (site μ j) : ℝ) * splitSymplecticContent inside (site μ j).natAbs =
    signedContent μ j
  rw [← splitSymplecticContent_add_above inside outside _ hsep, hfull]
  rfl

end ClassicalFPP.SectionFour
