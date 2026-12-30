import AlgebraicFPP.Symplectic.SplitCartanAssembly

/-! Equality of the signed multisets follows from equality at each positive level. -/

noncomputable section
open scoped Classical

namespace ClassicalFPP.SectionFour.RealFineSupport

variable {ι : Type} [Fintype ι]

theorem equal_of_fibres {β : Type} (c : ι → ℝ) (v w : ι → β)
    (h : ∀ a, 0 < a →
      (Finset.univ.filter fun i ↦ |c i| = a).val.map v =
      (Finset.univ.filter fun i ↦ |c i| = a).val.map w) :
    (Finset.univ.filter fun i ↦ c i ≠ 0).val.map v =
    (Finset.univ.filter fun i ↦ c i ≠ 0).val.map w := by
  let P := (Finset.univ.image fun i ↦ |c i|).filter (0 < ·)
  have aux (B : Finset ℝ) (hB : B ⊆ P) :
      (Finset.univ.filter fun i ↦ |c i| ∈ B).val.map v =
      (Finset.univ.filter fun i ↦ |c i| ∈ B).val.map w := by
    induction B using Finset.induction_on with
    | empty => simp
    | @insert a B hn ih =>
      have ha := (Finset.mem_filter.mp (hB (Finset.mem_insert_self _ _))).2
      have he (f : ι → β) :=
        partition_map f (fun i ↦ |c i| = a) (fun i ↦ |c i| ∈ B) (fun i ↦ |c i| ∈ insert a B)
          (fun i ↦ Finset.mem_insert) (fun i hi hj ↦ hn (hi ▸ hj))
      rw [he v, he w, h a ha, ih ((Finset.subset_insert a B).trans hB)]
  have hP (i : ι) : |c i| ∈ P ↔ c i ≠ 0 :=
    ⟨fun hi ↦ abs_pos.mp (Finset.mem_filter.mp hi).2,
     fun hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,abs_pos.mpr hi⟩⟩
  simpa only [hP] using aux P (by exact fun _ h ↦ h)

end ClassicalFPP.SectionFour.RealFineSupport
