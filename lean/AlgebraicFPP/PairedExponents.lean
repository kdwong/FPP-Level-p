import AlgebraicFPP.SymmetricExponents

/-! An angular difference and Hermitian symmetry determine the two
lists up to a common translation. The two matchings can be different. -/
noncomputable section
open scoped Classical
set_option autoImplicit false

namespace ClassicalFPP.SectionNine

variable {I L : Type} [Fintype I] {a : I → L} {x y : I → ℝ}

/-- The first matching pairs the entries with prescribed angular
difference. The second matches one list with the Hermitian dual of
the other, modulo a common central translation. -/
theorem paired_exponents (s : L → ℝ) (q r : Equiv.Perm I)
    (hq : ∀ i, a (q i) = a i) (hr : ∀ i, a (r i) = a i)
    (hd : ∀ i, x i - y (q i) = s (a i))
    (hh : ∀ i j, x i - x j = y (r j) - y (r i)) :
    ∃ u, SymmetricExponents a u ∧ ∃ c : ℝ,
      (∀ i, x i = u i / 2 + s (a i) / 2 + c) ∧
      (∀ i, y (q i) = u i / 2 - s (a i) / 2 + c) := by
  let t := r.trans q.symm
  have ht (i) : q (t i) = r i := q.apply_symm_apply _
  have hl (i) : a (t i) = a i := by rw [← hq (t i),ht,hr]
  have hy (i) : y (r i) = x (t i) - s (a i) := by
    have he := hd (t i)
    rw [ht,hl] at he
    linarith
  let u := fun i ↦ x i - x (t i)
  have hu (i) : u (t i) = -u i := by
    have he := hh i (t i)
    rw [hy,hy,hl] at he
    unfold u
    linarith
  refine ⟨u, ⟨t,hl,hu⟩, ?_⟩
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨0,fun i ↦ (h.false i).elim,fun i ↦ (h.false i).elim⟩
  | inr h =>
    obtain ⟨j⟩ := h
    let c := (x j + y (r j))/2
    have hx (i) : x i = u i / 2 + s (a i) / 2 + c := by
      unfold u c
      linarith [hy i,hh i j]
    exact ⟨c,hx,fun i ↦ by linarith [hx i,hd i]⟩

end ClassicalFPP.SectionNine
