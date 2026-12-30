import ClassicalFPP.SectionSixComplexRootSums
import ClassicalFPP.PairedRowCoordinates

/-! Positivity and half-sums of the two complex compact orthogonal rows. -/

noncomputable section
open Module
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {n : ℕ} {ι V : Type*} [AddCommGroup V] [Module ℂ V]
  (E : Type*) (e : Basis ι ℂ V) (f : Fin n → ι)

def complexPositiveRowRoots : Finset V :=
  (if Nonempty E then complexPositiveShortRowRoots e f else ∅) ∪ complexPositiveLongRowRoots e f

theorem complexPositiveRowRoots_mem_iff (η : V →+ ℝ)
    (hpos : ∀ i, 0 < η (e (f i))) (hanti : StrictAnti (fun i ↦ η (e (f i)))) (ν : V) :
    ν ∈ complexPositiveRowRoots E e f ↔ ν ∈ compactRowCoordinateRoots E (e ∘ f) ∧ 0 < η ν := by
  have hmem : ν ∈ complexPositiveRowRoots E e f ↔
      (Nonempty E ∧ ν ∈ complexPositiveShortRowRoots e f) ∨ ν ∈ complexPositiveLongRowRoots e f := by
    by_cases hE : Nonempty E <;> simp [complexPositiveRowRoots, hE]
  rw [hmem]
  constructor
  · rintro (⟨hE, hs⟩ | hl)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      have hp := hpos i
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
        · simpa [signedPositivePairRoot, Function.comp_apply] using add_pos (hpos i) (hpos j.val)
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
      simp only [map_neg, Function.comp_apply] at hp
      exact (not_lt_of_ge (neg_nonpos.mpr (hpos i).le) hp).elim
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
      simp only [map_neg, map_add, Function.comp_apply] at hp
      exact (not_lt_of_ge (neg_nonpos.mpr (add_pos (hpos i) (hpos j)).le) hp).elim

theorem complexPositiveRowRoots_halfSum (hf : Function.Injective f) :
    (1 / 2 : ℂ) • ∑ ν ∈ complexPositiveRowRoots E e f, ν =
      ∑ i : Fin n, (((n - (i.val + 1) : ℕ) : ℂ) + if Nonempty E then 1 / 2 else 0) • e (f i) := by
  by_cases hE : Nonempty E
  · simp only [complexPositiveRowRoots, if_pos hE]
    exact complexPositiveShortLongRowRoots_halfSum e f hf
  · simp only [complexPositiveRowRoots, if_neg hE, Finset.empty_union, add_zero]
    exact complexPositiveLongRowRoots_halfSum e f hf

theorem compactRowCoordinateRoots_map_self (A : V →ₗ[ℂ] V) (v : ι → V)
    (hA : ∀ i, A (v i) = v i) {ν : V} (hν : ν ∈ compactRowCoordinateRoots E v) : A ν = ν := by
  rcases hν with ⟨_, (⟨_, i, rfl | rfl⟩ | ⟨i, j, _, rfl | rfl | rfl⟩)⟩ <;>
    simp only [map_neg, map_add, map_sub, hA]

theorem compactRowCoordinateRoots_map_zero (A : V →ₗ[ℂ] V) (v : ι → V)
    (hA : ∀ i, A (v i) = 0) {ν : V} (hν : ν ∈ compactRowCoordinateRoots E v) : A ν = 0 := by
  rcases hν with ⟨_, (⟨_, i, rfl | rfl⟩ | ⟨i, j, _, rfl | rfl | rfl⟩)⟩ <;>
    simp [map_neg, map_add, map_sub, hA]

theorem compactRowCoordinateRoots_disjoint_basis {I K : Type*} (F : Type*)
    (b : Basis (I ⊕ K) ℂ V) :
    Disjoint (compactRowCoordinateRoots E (fun i ↦ b (.inl i)))
      (compactRowCoordinateRoots F (fun k ↦ b (.inr k))) := by
  let A : V →ₗ[ℂ] V := b.constr ℂ (Sum.elim (fun i ↦ b (.inl i)) (fun _ ↦ 0))
  apply Set.disjoint_left.mpr
  intro ν hνI hνK
  have hI := compactRowCoordinateRoots_map_self E A (fun i ↦ b (.inl i))
    (fun i ↦ by simp [A]) hνI
  have hK := compactRowCoordinateRoots_map_zero F A (fun k ↦ b (.inr k))
    (fun k ↦ by simp [A]) hνK
  exact hνI.1 (hI.symm.trans hK)

end ClassicalFPP.SectionSix
