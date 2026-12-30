import ClassicalFPP.SectionEightResidual

/-! The empty retained interval and the isolated zero. -/
noncomputable section
open scoped Classical
namespace ClassicalFPP.SectionEight.Longest
variable {ι : Type*} {S : Sites ι} {d : ℕ} {t : ℤ}

theorem nonzero (L : Longest S 0 t) (i : ι) : S.val i ≠ 0 := by
  intro h
  have R : Retains S 1 0 := by
    refine ⟨by omega,fun _ ↦ rfl,fun j hj ↦ ⟨i,?_⟩⟩
    unfold block
    omega
  have := L.maximal R
  omega

/-- In the absence of a retained interval, equality of compact entries
on opposite sides of the junction is impossible. -/
theorem strict_junction (L : Longest S 0 t) {i j : ι}
    (hi : 0 < S.val i) (hj : S.val j < 0) : S.val j + 4 < S.val i := by
  have := S.spacing (show i ≠ j from fun e ↦ by subst j; omega)
  by_contra h
  have R : Retains S 2 (S.val i - 2) := by
    refine ⟨by omega,by omega,?_⟩
    intro k hk
    by_cases he : k = 0
    · exact ⟨i,by unfold block; omega⟩
    exact ⟨j,by unfold block; omega⟩
  have := L.maximal R
  omega

theorem zero_of_one (L : Longest S 1 t) : ∃ z, S.val z = 0 := by
  obtain ⟨z,hz⟩ := L.occurs 0 (by omega)
  have := L.short (by omega)
  exact ⟨z,by unfold block at *; omega⟩

theorem at_most_one (L : Longest S 1 t) {i j : ι}
    (hi : S.radius i = 4) (hj : S.radius j = 4) : i = j := by
  by_contra hne
  have h := L.short (by omega)
  have he := S.spacing hne
  have hi' := S.sign i
  have hj' := S.sign j
  have hp : ∃ k, S.val k = 2 * ((1 : ℕ) : ℤ) + 2 := by
    by_cases h : S.val i = 4
    · exact ⟨i,by omega⟩
    exact ⟨j,by omega⟩
  have hn : ∃ k, S.val k = -2 * ((1 : ℕ) : ℤ) - 2 := by
    by_cases h : S.val i = -4
    · exact ⟨i,by omega⟩
    exact ⟨j,by omega⟩
  have := L.maximal (L.extend_pair h hp hn)
  omega

theorem opposite_free (L : Longest S 1 t) {i : ι}
    (hi : S.radius i = 4) {j : ι} (hj : S.val j ≠ 0) (hne : j ≠ i) :
    6 ≤ S.radius j := by
  obtain ⟨z,hz⟩ := L.zero_of_one
  have := S.zero_separated hz (show z ≠ j from fun h ↦ hj (h ▸ hz))
  have := S.radius_parity i j
  have : S.radius j ≠ 4 := fun h ↦ hne (L.at_most_one h hi)
  omega

theorem touching_content [Fintype ι] (L : Longest S 1 t) {i : ι} (hi : S.radius i = 4) :
    S.content i = 1 := by
  obtain ⟨z,hz⟩ := L.zero_of_one
  have hb : S.below i = {z} := by
    ext j
    rw [Sites.mem_below,Finset.mem_singleton,hi]
    constructor
    · intro h
      by_contra hne
      have := S.zero_separated hz (Ne.symm hne)
      omega
    rintro rfl
    simp [Sites.radius,hz]
  have ht : (S.tie i).card = 1 :=
    (S.small_iff_unique i).mpr fun _ h ↦ L.at_most_one (h.trans hi) hi
  rw [S.content_formula,hi,ht,hb,Finset.card_singleton]
  norm_num

end ClassicalFPP.SectionEight.Longest
