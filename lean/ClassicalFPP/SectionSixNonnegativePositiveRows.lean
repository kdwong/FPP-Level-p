import ClassicalFPP.SectionSixOriginalFullRoots
import ClassicalFPP.SectionSixOriginalCompactRho

/-! Positive full-root sums allowing a zero terminal type-D coordinate. -/

noncomputable section
open Module LieAlgebra LieModule
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem complexPositiveRowRoots_nonnegative_mem_iff {n : ℕ} {ι V : Type*}
    [AddCommGroup V] [Module ℂ V] (E : Type*) (e : Basis ι ℂ V) (f : Fin n → ι)
    (η : V →+ ℝ) (hnonneg : ∀ i, 0 ≤ η (e (f i)))
    (hshort : Nonempty E → ∀ i, 0 < η (e (f i)))
    (hanti : StrictAnti (fun i ↦ η (e (f i)))) (ν : V) :
    ν ∈ complexPositiveRowRoots E e f ↔ ν ∈ compactRowCoordinateRoots E (e ∘ f) ∧ 0 < η ν := by
  have hmem : ν ∈ complexPositiveRowRoots E e f ↔
      (Nonempty E ∧ ν ∈ complexPositiveShortRowRoots e f) ∨ ν ∈ complexPositiveLongRowRoots e f := by
    by_cases hE : Nonempty E <;> simp [complexPositiveRowRoots, hE]
  rw [hmem]
  constructor
  · rintro (⟨hE, hs⟩ | hl)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      have hp := hshort hE i
      have hn : (e ∘ f) i ≠ 0 := by
        intro he
        change e (f i) = 0 at he
        rw [he, map_zero] at hp
        exact (lt_irrefl 0) hp
      exact ⟨⟨hn, Or.inl ⟨hE, i, Or.inl rfl⟩⟩, hp⟩
    · obtain ⟨⟨i, j, b⟩, _, rfl⟩ := Finset.mem_image.mp hl
      have hp : 0 < η (signedPositivePairRoot (e ∘ f) ⟨i, j, b⟩) := by
        cases b
        · have hi := hanti j.property
          simpa [signedPositivePairRoot, Function.comp_apply, sub_eq_add_neg] using sub_pos.mpr hi
        · have hi := hanti j.property
          have hj := hnonneg j.val
          have hs : 0 < η (e (f i)) + η (e (f j.val)) := by linarith
          simpa [signedPositivePairRoot, Function.comp_apply] using hs
      have hn : signedPositivePairRoot (e ∘ f) ⟨i, j, b⟩ ≠ 0 := by
        intro he
        rw [he, map_zero] at hp
        exact (lt_irrefl 0) hp
      refine ⟨⟨hn, Or.inr ⟨i, j.val, ne_of_lt j.property, ?_⟩⟩, hp⟩
      cases b
      · exact Or.inl (by simp [signedPositivePairRoot, sub_eq_add_neg])
      · exact Or.inr (Or.inl (by simp [signedPositivePairRoot]))
  · rintro ⟨⟨_, (⟨hE, i, he | he⟩ | ⟨i, j, hij, he | he | he⟩)⟩, hp⟩
    · subst ν
      exact Or.inl ⟨hE, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    · subst ν
      have hi := hnonneg i
      simp only [map_neg, Function.comp_apply] at hp
      linarith
    · subst ν
      have hij' : i < j := by
        have hi : η (e (f j)) < η (e (f i)) := by
          simpa only [map_sub, Function.comp_apply, sub_pos] using hp
        exact hanti.lt_iff_gt.mp hi
      exact Or.inr (Finset.mem_image.mpr ⟨⟨i, ⟨j, hij'⟩, false⟩, Finset.mem_univ _, by
        simp [signedPositivePairRoot, sub_eq_add_neg]⟩)
    · subst ν
      rcases lt_or_gt_of_ne hij with hij' | hji
      · exact Or.inr (Finset.mem_image.mpr ⟨⟨i, ⟨j, hij'⟩, true⟩, Finset.mem_univ _, rfl⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨⟨j, ⟨i, hji⟩, true⟩, Finset.mem_univ _, by
          simp [signedPositivePairRoot, add_comm]⟩)
    · subst ν
      have hi := hnonneg i
      have hj := hnonneg j
      simp only [map_neg, map_add, Function.comp_apply] at hp
      linarith

section Cartan
variable {M ι : Type*} [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M]
  (h : LieSubalgebra ℂ M) [h.IsCartanSubalgebra]
  {n : ℕ} (E : Type*) (e : Basis ι ℂ (Module.Dual ℂ h)) (f : Fin n → ι) (T : h)
  (hroots : Set.range (fun α : h.root ↦ α.val.toLinear) = compactRowCoordinateRoots E (e ∘ f))
  (hnonneg : ∀ i, 0 ≤ (e (f i) T).re)
  (hshort : Nonempty E → ∀ i, 0 < (e (f i) T).re)
  (hanti : StrictAnti (fun i ↦ (e (f i) T).re))

include hroots hnonneg hshort hanti in
theorem complexOneRow_positive_root_finset :
    ((Finset.univ.filter (fun α : h.root ↦ 0 < (α.val T).re)).image
      (fun α ↦ α.val.toLinear)) = complexPositiveRowRoots E e f := by
  let η := cartanWeightRealEvaluation h T
  ext ν
  rw [complexPositiveRowRoots_nonnegative_mem_iff E e f η hnonneg hshort hanti ν]
  constructor
  · rintro hν
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hν
    refine ⟨?_, (Finset.mem_filter.mp hα).2⟩
    rw [← hroots]
    exact Set.mem_range_self α
  · rintro ⟨hr, hp⟩
    rw [← hroots] at hr
    obtain ⟨α, hα⟩ := hr
    refine Finset.mem_image.mpr ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hα⟩
    change 0 < ((α.val.toLinear : Module.Dual ℂ h) T).re
    change (α.val.toLinear : Module.Dual ℂ h) = ν at hα
    rw [hα]
    exact hp

include hroots hnonneg hshort hanti in
theorem complexOneRow_actual_halfSum (hf : Function.Injective f) :
    (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter (fun α : h.root ↦ 0 < (α.val T).re), α.val.toLinear =
      ∑ i : Fin n, (((n - (i.val + 1) : ℕ) : ℂ) + if Nonempty E then 1 / 2 else 0) • e (f i) := by
  have hs : (∑ α ∈ Finset.univ.filter (fun α : h.root ↦ 0 < (α.val T).re), α.val.toLinear) =
      ∑ ν ∈ complexPositiveRowRoots E e f, ν := by
    rw [← complexOneRow_positive_root_finset h E e f T hroots hnonneg hshort hanti]
    rw [Finset.sum_image (fun α _ β _ he ↦ cartanRoot_toLinear_injective h he)]
  rw [hs, complexPositiveRowRoots_halfSum E e f hf]

end Cartan
end ClassicalFPP.SectionSix
