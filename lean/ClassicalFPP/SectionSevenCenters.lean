import ClassicalFPP.SectionSevenExterior
import ClassicalFPP.SectionSevenZero

/-! Locations of the centres at the upper end of the retained rows. -/

noncomputable section
open scoped Classical
open ClassicalFPP.SectionSix
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace ClassicalFPP.SectionSeven

variable {a b : ℕ} {α : Weight a} {β : Weight b}

theorem odd_content (i : Fin b) :
    spinContent β α 1 0 i = content (diagram α β) 0 (site β 1 i) := by
  norm_num [spinContent, rowContent, diagram]

theorem even_content (i : Fin a) :
    spinContent α β 0 1 i = content (diagram α β) 0 (site α 0 i) := by
  rw [spinContent, rowContent_swap β α]
  norm_num [diagram]

namespace Cut
variable (C : Cut α β)

theorem degree_content (i : Fin (rank α β)) :
    spinContent α β 0 1 (tailIndex C.size i) = centre (C.degree i) := by
  rw [even_content]
  obtain ⟨_, _, _, h, _⟩ := C.pair i
  exact h

include C in
theorem half_retained {j : Fin b} (hj : β j = 0) :
    site β 1 j ∈ retainedSites β α 1 0 := by
  have h := (SectionFive.zero_iff_tail C.odd j).mp hj
  change b - zeroLength β ≤ j.val at h
  refine Multiset.mem_filter.mpr ⟨site_mem_sites β α _, ?_⟩
  have := j.isLt
  unfold site
  omega

/-- Every even site of content less than one is a retained degree-two
plane. This assertion uses the corrected exterior estimate. -/
theorem small_even {i : Fin a} (hsmall : spinContent α β 0 1 i < 1) :
    ∃ j : Fin (rank α β), C.degree j = 2 ∧ i = tailIndex C.size j := by
  have hin : site α 0 i ≤ 2 * zeroLength β := by
    by_contra! h
    have he : site α 0 i ∈ exteriorSites β α 1 0 :=
      Multiset.mem_filter.mpr ⟨by rw [sites_swap]; exact site_mem_sites α β _, by omega⟩
    rw [even_content] at hsmall
    linarith [(C.exterior_bound he).1, Nat.cast_nonneg (α := ℝ) (multiplicity α β)]
  have hi := (C.index_iff i).mp hin
  have hs := C.size
  let j : Fin (rank α β) := ⟨i.val - (a - rank α β), by omega⟩
  have eq : i = tailIndex C.size j := Fin.ext (by
    change i.val = a - rank α β + (i.val - (a - rank α β)); omega)
  rw [eq, C.degree_content, centre] at hsmall
  have h : (C.degree j : ℝ) < 3 := by linarith
  have : C.degree j < 3 := by exact_mod_cast h
  exact ⟨j, by have := (C.degrees j).1; omega, eq⟩

/-- Either obstructed upper site is paired with the very first odd
half. Consequently its increase is free in the whole odd row. -/
theorem upper_odd {j : Fin (rank α β)}
    (first : ∀ i, i < j → C.degree j < C.degree i)
    (blocked : ¬ RaiseFree α (tailIndex C.size j)) :
    ∃ z : Fin b, spinContent β α 1 0 z = centre (C.degree j) ∧ RaiseFree β z := by
  obtain ⟨_, alt⟩ := C.obstruction first blocked
  obtain ⟨B, hB, pair, _, hc⟩ := C.pair j
  obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hB
  refine ⟨z, (odd_content z).trans hc, ?_⟩
  have hs := C.exposed
  have h := SectionFive.zero_iff_tail C.odd z
  change β z = 0 ↔ b - zeroLength β ≤ z.val at h
  have hz := z.isLt
  have he : z.val = b - zeroLength β ∧ β z = 0 := by
    simp only [site] at pair alt
    omega
  intro i hi
  have hx := SectionFive.zero_iff_tail C.odd i
  change β i = 0 ↔ b - zeroLength β ≤ i.val at hx
  omega

end Cut
end ClassicalFPP.SectionSeven
