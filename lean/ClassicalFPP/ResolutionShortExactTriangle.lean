import ClassicalFPP.ExtendShortExact
import ClassicalFPP.ExtConeRepresentative
import Mathlib.CategoryTheory.Abelian.Projective.Extend

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Abelian DerivedCategory

namespace ClassicalFPP

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasExt.{v} C] [HasDerivedCategory.{w} C]

/-- The native short-exact Ext class is the actual derived connecting
morphism of the coefficient sequence placed in degree zero. -/
theorem extClass_hom_eq_triangleOfSESδ (S : ShortComplex C) (hS : S.ShortExact) :
    hS.extClass.hom =
      triangleOfSESδ (hS.map_of_exact (HomologicalComplex.single C (.up ℤ) 0)) := by
  let S' := S.map (CochainComplex.singleFunctor C 0)
  let q := CochainComplex.mappingCone.descShortComplex S'
  letI : QuasiIso q := CochainComplex.mappingCone.quasiIso_descShortComplex (S := S')
    (hS.map_of_exact (HomologicalComplex.single C (.up ℤ) 0))
  apply (cancel_epi (DerivedCategory.Q.map q)).mp
  rw [extClass_cone_representative S hS]
  convert (descShortComplex_triangleOfSESδ
    (hS.map_of_exact (HomologicalComplex.single C (.up ℤ) 0))).symm using 1 <;> rfl

/-- The augmentations of an actual short exact sequence of projective
resolutions identify its derived connecting morphism with the native Ext class. -/
theorem projectiveResolution_triangleOfSESδ_naturality
    (S : ShortComplex C) (hS : S.ShortExact)
    (R₁ : ProjectiveResolution S.X₁) (R₂ : ProjectiveResolution S.X₂)
    (R₃ : ProjectiveResolution S.X₃)
    (a : ProjectiveResolution.Hom R₁ R₂ S.f)
    (b : ProjectiveResolution.Hom R₂ R₃ S.g)
    (hz : a.hom ≫ b.hom = 0)
    (hR : (ShortComplex.mk a.hom b.hom hz).ShortExact) :
    triangleOfSESδ (extendFunctor_map_shortExact ComplexShape.embeddingDownNat
      (ShortComplex.mk a.hom b.hom hz) hR) ≫
        (DerivedCategory.Q.map R₁.π')⟦(1 : ℤ)⟧' =
      DerivedCategory.Q.map R₃.π' ≫ hS.extClass.hom := by
  let t : (ShortComplex.mk a.hom b.hom hz).map
      (ComplexShape.embeddingDownNat.extendFunctor C) ⟶
        S.map (CochainComplex.singleFunctor C 0) :=
    { τ₁ := R₁.π'
      τ₂ := R₂.π'
      τ₃ := R₃.π'
      comm₁₂ := a.hom'_comp_π'.symm
      comm₂₃ := b.hom'_comp_π'.symm }
  rw [extClass_hom_eq_triangleOfSESδ]
  exact triangleOfSESδ_naturality
    (extendFunctor_map_shortExact ComplexShape.embeddingDownNat _ hR)
    (hS.map_of_exact (HomologicalComplex.single C (.up ℤ) 0)) t

end ClassicalFPP

