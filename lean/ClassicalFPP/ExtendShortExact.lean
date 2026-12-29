import SharedGK.Modules.Basic
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ClassicalFPP

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}

/-- Extension by zero along an embedding of complex shapes preserves
short exact sequences of complexes. -/
theorem extendFunctor_map_shortExact (e : c.Embedding c')
    (S : ShortComplex (HomologicalComplex C c)) (hS : S.ShortExact) :
    (S.map (e.extendFunctor C)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i'
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi
    let t : ((S.map (e.extendFunctor C)).map (HomologicalComplex.eval C c' i')) ≅
        S.map (HomologicalComplex.eval C c i) :=
      ShortComplex.isoMk (S.X₁.extendXIso e hi) (S.X₂.extendXIso e hi)
        (S.X₃.extendXIso e hi)
        (by
          change (S.X₁.extendXIso e hi).hom ≫ S.f.f i =
            (HomologicalComplex.extendMap S.f e).f i' ≫ (S.X₂.extendXIso e hi).hom
          rw [HomologicalComplex.extendMap_f _ _ hi]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
        (by
          change (S.X₂.extendXIso e hi).hom ≫ S.g.f i =
            (HomologicalComplex.extendMap S.g e).f i' ≫ (S.X₃.extendXIso e hi).hom
          rw [HomologicalComplex.extendMap_f _ _ hi]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
    exact ShortComplex.shortExact_of_iso t.symm
      (hS.map_of_exact (HomologicalComplex.eval C c i))
  · have hz : ∀ i, e.f i ≠ i' := fun i h ↦ hi ⟨i, h⟩
    exact
      { exact := ShortComplex.exact_of_isZero_X₂ _ (S.X₂.isZero_extend_X e i' hz)
        mono_f := (S.X₁.isZero_extend_X e i' hz).mono _
        epi_g := (S.X₃.isZero_extend_X e i' hz).epi _ }

end ClassicalFPP

