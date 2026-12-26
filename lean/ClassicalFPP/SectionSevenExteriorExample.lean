import ClassicalFPP.SectionSevenContents

/-! The exterior estimate of Lemma 7.3 at adjacent single sites. -/

open ClassicalFPP.SectionSix
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionSeven

/-- The compact rows (3/2,3/2 | 3/2,1/2) have s=r=1. The retained
double site is 3/2. Both exterior sites 7/2 and 9/2 have content m+1.
Thus the occupancy argument must allow equality at a second site. -/
theorem adjacent_exterior_sites :
    let α : Weight 2 := fun _ ↦ 1
    let β : Weight 2 := fun j ↦ if j.val = 0 then 1 else 0
    let S := sites β α 1 0
    Antitone α ∧ Antitone β ∧ zeroLength α = 0 ∧ zeroLength β = 1 ∧
    retainedRank α (zeroLength β) 1 0 = 1 ∧
    3 ∈ exteriorSites β α 1 0 ∧ 4 ∈ exteriorSites β α 1 0 ∧
    S.count 3 = 1 ∧ S.count 4 = 1 ∧
    content S 0 1 = 1 / 2 ∧ content S 0 3 = 1 ∧ content S 0 4 = 1 := by
  intro α β S
  have h₂ : Antitone β := by
    intro i j h
    unfold β
    split_ifs <;> omega
  have E : S = (1 ::ₘ 1 ::ₘ 3 ::ₘ 4 ::ₘ (0 : Multiset ℕ)) := by
    have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    simp [S, sites, rowSites, hu, site, α, β]
    decide
  have hz : zeroLength β = 1 := by unfold β; decide
  have hr : retainedRank α (zeroLength β) 1 0 = 1 := by unfold α β; decide
  have hx : 3 ∈ exteriorSites β α 1 0 ∧ 4 ∈ exteriorSites β α 1 0 := by
    change 3 ∈ S.filter (fun B ↦ ¬ B < 2 * zeroLength β + 1) ∧
      4 ∈ S.filter (fun B ↦ ¬ B < 2 * zeroLength β + 1)
    simp [E, hz]
  refine ⟨fun _ _ _ ↦ le_rfl, h₂, ?_, hz, hr, hx.1, hx.2, ?_⟩
  · unfold α; decide
  rw [E]
  norm_num [content, rawContent, Multiset.filter_singleton, Multiset.filter_cons]

end ClassicalFPP.SectionSeven
