import ClassicalFPP.SectionSevenPosition

/-! The interface with the zero block and the direction of an inward witness. -/

noncomputable section
open scoped Classical
open ClassicalFPP.UnitaryBlockDatum
set_option autoImplicit false
set_option maxHeartbeats 600000

open ClassicalFPP.SectionSix
namespace ClassicalFPP.SectionSeven

variable {p q a b ε δ : ℕ} {α : Weight a} {β : Weight b}
  {d : UnitaryBlockDatum p q} {s : ℝ}

namespace Position
variable (C : Position α β ε δ d s) (hε : ε ≤ 1) (hδ : δ ≤ 1)
  (hα : Antitone α) (hβ : Antitone β) (hd : d.IsValid)

include hε hδ hα hβ hd in
theorem blocked_first (r k) (hr : C.blocked r k) : k.val = 0 := by
  by_contra hn
  let l : Fin d.length := ⟨0, by omega⟩
  have hlt := hd.2.1 (show l < k from Fin.lt_def.mpr (Nat.pos_of_ne_zero hn))
  change (d.block l).content < (d.block k).content at hlt
  obtain ⟨B, hB, h⟩ := C.block_mem hδ hd l
  have hp : 0 < content (sites α β ε δ) (((ε : ℝ) + δ) / 2 - 1 / 2) B := by
    rw [h]; exact sub_pos.mpr (C.positive l)
  cases r
  · obtain ⟨j, hj, obs⟩ := hr
    have hjc := C.bottom_content j
    rw [hj, spinContent, rowContent] at hjc
    rw [sites_swap, add_comm (ε : ℝ)] at h
    rw [sites_swap, add_comm (ε : ℝ)] at hp
    rw [sites_swap] at hB
    have le := content_monotone_on_sites hβ hα (((δ : ℝ) + ε) / 2 - 1 / 2)
      (site_mem_sites β α _) hB (obs.minimal hβ hα hε hB hp)
    linarith
  obtain ⟨i, hi, obs⟩ := hr
  have hic := C.top_content i
  rw [hi, spinContent, rowContent] at hic
  have le := content_monotone_on_sites hα hβ (((ε : ℝ) + δ) / 2 - 1 / 2)
    (site_mem_sites α β _) hB (obs.minimal hα hβ hδ hB hp)
  linarith

include hε hδ hα hβ in
theorem blocked_unique (r k) (hr : C.blocked r k) : ¬ C.blocked (!r) k := by
  intro hn
  cases r
  · obtain ⟨j, _, hj⟩ := hr
    obtain ⟨i, _, hi⟩ := hn
    exact hi.other_free hα hβ hε hδ _ hj
  obtain ⟨i, _, hi⟩ := hr
  obtain ⟨j, _, hj⟩ := hn
  exact hi.other_free hα hβ hε hδ _ hj

include hε hδ hα hβ in
theorem blocked_small (r k) (hr : C.blocked r k) : (d.block k).content ≤ s + 1 := by
  cases r
  · obtain ⟨j, rfl, hj⟩ := hr
    linarith [(hj.bound hβ hα hε).1, C.bottom_content j]
  obtain ⟨i, rfl, hi⟩ := hr
  linarith [(hi.bound hα hβ hδ).1, C.top_content i]

private theorem sizes {k : Fin d.length} (hv : (d.block k).IsValid)
    (hn : (d.block k).shape ≠ .trapezoid) :
    (d.block k).topSize = (d.block k).bottomSize := by
  have he := hv.2.1
  cases hh : (d.block k).shape <;> simp [hh] at he hn <;> exact he

include hε hδ hα hβ hd in
theorem blocked_rectangle (r k) (hr : C.blocked r k) (rect : (d.block k).shape = .rectangle) :
    (d.block k).content ≤ s + 1 / 2 := by
  have he := sizes (hd.1 k) (by simp [rect])
  cases r
  · obtain ⟨j, hj, obs⟩ := hr
    obtain ⟨i, _, hm⟩ := C.mate_bottom hδ hd k he j hj
    norm_num [rect, UnitaryBlock.orientationOffset] at hm
    have ht := double_site_count (show site β δ (C.bottom j) = site α ε (C.top i) from
      by exact_mod_cast (sub_eq_zero.mp hm).symm)
    have hu := C.bottom_content j
    rw [hj] at hu
    linarith [((obs.bound hβ hα hε).2 ht)]
  obtain ⟨i, hi, obs⟩ := hr
  obtain ⟨j, _, hm⟩ := C.mate_top hδ hd k he i hi
  norm_num [rect, UnitaryBlock.orientationOffset] at hm
  have ht := double_site_count (show site α ε (C.top i) = site β δ (C.bottom j) from
    by exact_mod_cast sub_eq_zero.mp hm)
  have hu := C.top_content i
  rw [hi] at hu
  linarith [((obs.bound hα hβ hδ).2 ht)]

include hε hδ hα hβ hd in
theorem blocked_inward (r k) (hr : C.blocked r k) (hn : (d.block k).shape ≠ .trapezoid) :
    Fits (d.block k) r := by
  have he := sizes (hd.1 k) hn
  cases r
  · obtain ⟨j, hj, obs⟩ := hr
    obtain ⟨i, _, hm⟩ := C.mate_bottom hδ hd k he j hj
    have hp := C.top_positive i
    rw [spinContent, rowContent_swap β α] at hp
    have hmin : site β δ (C.bottom j) ≤ site α ε (C.top i) :=
      obs.minimal hβ hα hε (by rw [sites_swap]; exact site_mem_sites α β _) hp
    have hmin' : (site β δ (C.bottom j) : ℝ) ≤ site α ε (C.top i) := by exact_mod_cast hmin
    have ho : 0 ≤ (d.block k).orientationOffset := by linarith
    revert hn ho
    cases hx : (d.block k).shape <;> norm_num [Fits, hx, UnitaryBlock.orientationOffset]
  obtain ⟨i, hi, obs⟩ := hr
  obtain ⟨j, _, hm⟩ := C.mate_top hδ hd k he i hi
  have hp := C.bottom_positive j
  rw [spinContent, rowContent_swap α β] at hp
  have hmin : site α ε (C.top i) ≤ site β δ (C.bottom j) :=
    obs.minimal hα hβ hδ (by rw [sites_swap]; exact site_mem_sites β α _) hp
  have hmin' : (site α ε (C.top i) : ℝ) ≤ site β δ (C.bottom j) := by exact_mod_cast hmin
  have ho : (d.block k).orientationOffset ≤ 0 := by linarith
  revert hn ho
  cases hx : (d.block k).shape <;> norm_num [Fits, hx, UnitaryBlock.orientationOffset]

/-- The actual boundary of the two original half-integral rows. -/
def boundary : LowerBoundary d s where
  blocked := C.blocked
  first := C.blocked_first hε hδ hα hβ hd
  unique := C.blocked_unique hε hδ hα hβ
  small := C.blocked_small hε hδ hα hβ
  rectangle := C.blocked_rectangle hε hδ hα hβ hd
  inward := C.blocked_inward hε hδ hα hβ hd

end Position
end ClassicalFPP.SectionSeven
