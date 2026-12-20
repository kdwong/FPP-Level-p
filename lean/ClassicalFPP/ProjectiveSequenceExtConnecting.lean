import ClassicalFPP.ResolutionShortExactTriangle
import ClassicalFPP.ConeDerivedConnecting

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Abelian CochainComplex.HomComplex

namespace ClassicalFPP

set_option allowUnsafeReducibility true in
attribute [local irreducible] ProjectiveResolution.extEquivCohomologyClass

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C] {Y : C}

/-- In an actual short exact sequence of projective resolutions, the
quotient cocycle of a lifted Hom cochain represents the native Ext operation. -/
theorem projectiveSequence_extClass_comp_of_cochains
    (S : ShortComplex C) (hS : S.ShortExact)
    (R₁ : ProjectiveResolution S.X₁) (R₂ : ProjectiveResolution S.X₂)
    (R₃ : ProjectiveResolution S.X₃)
    (a : ProjectiveResolution.Hom R₁ R₂ S.f)
    (b : ProjectiveResolution.Hom R₂ R₃ S.g)
    (hz : a.hom ≫ b.hom = 0)
    (hR : (ShortComplex.mk a.hom b.hom hz).ShortExact)
    (n : ℕ)
    (z : Cocycle R₁.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ))
    (β : Cochain R₂.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ))
    (x : Cocycle R₃.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) ((n + 1 : ℕ) : ℤ))
    (ha : (Cochain.ofHom a.hom').comp β (zero_add _) = z.1)
    (hb : (Cochain.ofHom b.hom').comp x.1 (zero_add _) =
      δ (n : ℤ) ((n + 1 : ℕ) : ℤ) β) :
    R₃.extEquivCohomologyClass.symm (.mk x) =
      ((n + 1 : ℕ) : ℤ).negOnePow •
        hS.extClass.comp (R₁.extEquivCohomologyClass.symm (.mk z)) (by omega) := by
  letI := HasDerivedCategory.standard C
  let S' := (ShortComplex.mk a.hom b.hom hz).map
    (ComplexShape.embeddingDownNat.extendFunctor C)
  have hS' : S'.ShortExact :=
    extendFunctor_map_shortExact ComplexShape.embeddingDownNat _ hR
  have hc := mappingCone_desc_derived_connecting S' hS' (by omega) z β x ha hb
  have ht := projectiveResolution_triangleOfSESδ_naturality S hS R₁ R₂ R₃ a b hz hR
  let ξ := R₁.extEquivCohomologyClass.symm (.mk z)
  have hs (e : Ext S.X₃ Y (n + 1)) :
      (((n + 1 : ℕ) : ℤ).negOnePow • e).hom =
        ((n + 1 : ℕ) : ℤ).negOnePow • e.hom :=
    map_zsmul_unit Ext.homAddEquiv _ e
  apply Ext.ext
  apply (cancel_epi (DerivedCategory.Q.map R₃.π')).mp
  calc
    _ = ShiftedHom.map (Cocycle.equivHomShift.symm x) DerivedCategory.Q :=
      projectiveExt_leftRepresentative R₃ x
    _ = ((n + 1 : ℕ) : ℤ).negOnePow •
        ShiftedHom.comp (DerivedCategory.triangleOfSESδ hS')
          (ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q) (by omega) := hc
    _ = ((n + 1 : ℕ) : ℤ).negOnePow •
        ShiftedHom.comp (DerivedCategory.triangleOfSESδ hS')
          (DerivedCategory.Q.map R₁.π' ≫ ξ.hom) (by omega) := by
      rw [projectiveExt_leftRepresentative R₁ z]
    _ = ((n + 1 : ℕ) : ℤ).negOnePow •
        ShiftedHom.comp
          (DerivedCategory.triangleOfSESδ hS' ≫ (DerivedCategory.Q.map R₁.π')⟦(1 : ℤ)⟧')
          ξ.hom (by omega) := by
      simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]
    _ = ((n + 1 : ℕ) : ℤ).negOnePow •
        ShiftedHom.comp (DerivedCategory.Q.map R₃.π' ≫ hS.extClass.hom)
          ξ.hom (by omega) := by rw [ht]
    _ = _ := by
      rw [hs, Ext.comp_hom, Linear.comp_units_smul]
      simp only [ShiftedHom.comp, Category.assoc]
      rfl

end ClassicalFPP

