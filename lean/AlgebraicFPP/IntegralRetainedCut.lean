import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralContents
import ClassicalFPP.SectionSixMatchedSpectrum

/-! The singularization at the cutoff of Lemma 6.3. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionSix
namespace IntegralCut

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}
    (ha : Antitone α) (hb : Antitone β)
    (hd : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)

local notation "C" => content (sites α β ε δ) (((ε : ℝ) + δ) / 2)
local notation "exts" => exteriorSites α β ε δ

/-- A site has grade one if its content is at least the content
of some exterior site.  The extension to negative contents is odd. -/
def above (α : Weight a) (β : Weight b) (ε δ : ℕ) (x : ℝ) : ℝ :=
  if ∃ t ∈ exteriorSites α β ε δ, content (sites α β ε δ) (((ε : ℝ) + δ) / 2) t ≤ x
  then 1 else 0

def grade (α : Weight a) (β : Weight b) (ε δ : ℕ) (x : ℝ) :=
  above α β ε δ x - above α β ε δ (-x)

theorem monotone : Monotone (grade α β ε δ) := by
  have up : Monotone (above α β ε δ) := by
    intro x y h
    unfold above
    split
    next he =>
      obtain ⟨t,ht,hx⟩ := he
      rw [if_pos (show ∃ t ∈ exts, (C) t ≤ y from ⟨t,ht,hx.trans h⟩)]
    split <;> simp
  intro x y h
  exact sub_le_sub (up h) (up (neg_le_neg h))

theorem odd (x : ℝ) : grade α β ε δ (-x) = -grade α β ε δ x := by
  rw [grade,grade,neg_neg,neg_sub]

include ha hb hd in
theorem zero_iff {t : ℕ} (ht : t ∈ sites α β ε δ) :
    grade α β ε δ ((C) t) = 0 ↔ t < 2 * zeroLength α + ε := by
  have hn : ¬ ∃ j ∈ exts, (C) j ≤ -((C) t) := by
    rintro ⟨j,hj,h⟩
    exact (exterior_content_positive ha hb hd hj).not_ge
      (h.trans (neg_nonpos.mpr (le_max_left _ _)))
  rw [grade,above,above,if_neg hn,sub_zero]
  by_cases h : t < 2 * zeroLength α + ε
  · have hh : ¬ ∃ j ∈ exts, (C) j ≤ (C) t := by
      rintro ⟨j,hj,h'⟩
      exact (retained_exterior_content_gap ha hb hd
        (Multiset.mem_filter.mpr ⟨ht,h⟩) hj).not_ge h'
    simp only [if_neg hh, h]
  rw [if_pos (show ∃ j ∈ exts, (C) j ≤ (C) t from
    ⟨t,Multiset.mem_filter.mpr ⟨ht,h⟩,le_rfl⟩)]
  simp [h]

include ha hb hd in
theorem first (i : Fin a) :
    grade α β ε δ (rowContent α β ε δ 0 i) = 0 ↔ a - zeroLength α ≤ i.val := by
  rw [rowContent,sub_zero,zero_iff ha hb hd (site_mem_sites α β i),site]
  have he := SectionFive.zero_iff_tail ha i
  change α i = 0 ↔ a - zeroLength α ≤ i.val at he
  have hl := SectionFive.zeroLength_le α
  change zeroLength α ≤ a at hl
  omega

include ha hb hd in
theorem second (j : Fin b) :
    grade α β ε δ (rowContent β α δ ε 0 j) = 0 ↔ b - retainedRank β (zeroLength α) ε δ ≤ j.val := by
  have hm : site β δ j ∈ sites α β ε δ := by
    rw [← sites_swap α β]
    exact site_mem_sites β α j
  rw [rowContent_swap α β,sub_zero,zero_iff ha hb hd hm]
  exact retained_iff_tail hb j

#print axioms first
#print axioms second
end IntegralCut
end ClassicalFPP.SectionSix
