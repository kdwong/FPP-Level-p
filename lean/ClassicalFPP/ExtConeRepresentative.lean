import ClassicalFPP.ProjectiveInjectiveExtComparison
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Abelian DerivedCategory
open CochainComplex.HomComplex

namespace ClassicalFPP

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C] [HasDerivedCategory.{w} C]

/-- The standard cone quasi-isomorphism is the actual left representative
of the ordinary Ext class of a short exact sequence. -/
theorem extClass_cone_representative (S : ShortComplex C) (hS : S.ShortExact) :
    let S' := S.map (CochainComplex.singleFunctor C 0)
    DerivedCategory.Q.map (CochainComplex.mappingCone.descShortComplex S') ≫ hS.extClass.hom =
      ShiftedHom.map (CochainComplex.mappingCone.triangle S'.f).mor₃ DerivedCategory.Q := by
  dsimp only
  rw [ShortComplex.ShortExact.extClass_hom]
  dsimp only [ShortComplex.ShortExact.singleδ]
  have he (Z : C) :
      (((SingleFunctors.evaluation C (DerivedCategory C) 0).mapIso (singleFunctorsPostcompQIso C)).hom.app Z) =
        𝟙 _ := by
    change ((singleFunctorsPostcompQIso C).hom.hom 0).app Z = 𝟙 _
    rw [singleFunctorsPostcompQIso_hom_hom]
    rfl
  have hi (Z : C) :
      (((SingleFunctors.evaluation C (DerivedCategory C) 0).mapIso (singleFunctorsPostcompQIso C)).inv.app Z) =
        𝟙 _ := by
    change ((singleFunctorsPostcompQIso C).inv.hom 0).app Z = 𝟙 _
    rw [singleFunctorsPostcompQIso_inv_hom]
    rfl
  rw [he, hi]
  change DerivedCategory.Q.map
      (CochainComplex.mappingCone.descShortComplex (S.map (CochainComplex.singleFunctor C 0))) ≫
      (𝟙 (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj S.X₃)) ≫
        triangleOfSESδ (hS.map_of_exact (HomologicalComplex.single C (ComplexShape.up ℤ) 0)) ≫
          (𝟙 (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj S.X₁)))⟦(1 : ℤ)⟧') = _
  dsimp only [ShortComplex.map, CochainComplex.singleFunctor, CochainComplex.singleFunctors]
  erw [(shiftFunctor (DerivedCategory C) (1 : ℤ)).map_id, Category.comp_id]
  simpa only [Category.id_comp, ShortComplex.map, ShiftedHom.map,
    CochainComplex.mappingCone.triangle_obj₁] using DerivedCategory.descShortComplex_triangleOfSESδ
    (hS.map_of_exact (HomologicalComplex.single C (ComplexShape.up ℤ) 0))

end ClassicalFPP
