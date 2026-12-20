import ClassicalFPP.CocycleBoundaryComparison
import ClassicalFPP.ConeCocycleBoundary
import ClassicalFPP.ResolutionCochainSigns

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Abelian CochainComplex.HomComplex

namespace ClassicalFPP

set_option allowUnsafeReducibility true in
attribute [local irreducible] InjectiveResolution.extEquivCohomologyClass

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C] {Y : C}

private theorem shiftedHom_comp_postcompose {D : Type*} [Category D] [HasShift D ℤ]
    {A B E F : D} {a b c : ℤ} (f : ShiftedHom A B a) (g : ShiftedHom B E b)
    (u : E ⟶ F) (h : b + a = c) :
    f.comp g h ≫ u⟦c⟧' = f.comp (g ≫ u⟦b⟧') h := by
  rw [← ShiftedHom.comp_mk₀ _ 0 rfl u,
    ShiftedHom.comp_assoc _ _ _ h (zero_add b) (by omega),
    ShiftedHom.comp_mk₀]

/-- The actual first-variable Ext operation is represented by the signed
quotient cocycle of an injective coefficient lift, in every degree. -/
theorem injectiveExt_extClass_comp_of_cone (I : InjectiveResolution Y)
    (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj S.X₁) I.cochainComplex (n : ℤ))
    (β : Cochain ((CochainComplex.singleFunctor C 0).obj S.X₂) I.cochainComplex (n : ℤ))
    (x : Cocycle ((CochainComplex.singleFunctor C 0).obj S.X₃) I.cochainComplex ((n + 1 : ℕ) : ℤ))
    (hz : (Cochain.ofHom ((CochainComplex.singleFunctor C 0).map S.f)).comp β (zero_add _) = z.1)
    (hx : (Cochain.ofHom ((CochainComplex.singleFunctor C 0).map S.g)).comp x.1 (zero_add _) =
      δ (n : ℤ) ((n + 1 : ℕ) : ℤ) β) :
    I.extEquivCohomologyClass.symm (.mk x) =
      ((n + 1 : ℕ) : ℤ).negOnePow •
        hS.extClass.comp (I.extEquivCohomologyClass.symm (.mk z)) (by omega) := by
  letI := HasDerivedCategory.standard C
  let S' := S.map (CochainComplex.singleFunctor C 0)
  let q := CochainComplex.mappingCone.descShortComplex S'
  letI : QuasiIso q := CochainComplex.mappingCone.quasiIso_descShortComplex (S := S')
    (hS.map_of_exact (HomologicalComplex.single C (.up ℤ) 0))
  let c := Cocycle.equivHomShift (K := CochainComplex.mappingCone S'.f) (n := ((n + 1 : ℕ) : ℤ))
    (ShiftedHom.comp (CochainComplex.mappingCone.triangle S'.f).mor₃
      (Cocycle.equivHomShift.symm z) (by omega))
  let γ := CochainComplex.mappingCone.descCochain S'.f
    (0 : Cochain S'.X₁ I.cochainComplex ((n : ℤ) - 1)) β (by omega)
  have hb : δ (n : ℤ) ((n + 1 : ℕ) : ℤ) γ =
      (x.precomp q).1 - (((n + 1 : ℕ) : ℤ).negOnePow • c).1 := by
    exact (eq_sub_iff_add_eq).mpr
      (mappingCone_desc_boundary S' (by omega) z β x hz hx).symm
  have hm := shiftedHom_map_eq_of_boundary (x.precomp q)
    (((n + 1 : ℕ) : ℤ).negOnePow • c) γ (by omega) hb
  erw [Cocycle.equivHomShift_symm_precomp,
    ← ShiftedHom.mk₀_comp 0 rfl q, ShiftedHom.map_comp, ShiftedHom.map_mk₀,
    ShiftedHom.mk₀_comp, map_zsmul_unit] at hm
  have hm' : DerivedCategory.Q.map q ≫
      ShiftedHom.map (Cocycle.equivHomShift.symm x) DerivedCategory.Q =
      ((n + 1 : ℕ) : ℤ).negOnePow •
        (ShiftedHom.map (CochainComplex.mappingCone.triangle S'.f).mor₃ DerivedCategory.Q).comp
          (ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q) (by omega) := by
    simp only [Units.smul_def, ShiftedHom.map_smul, c, AddEquiv.symm_apply_apply,
      ShiftedHom.map_comp, CochainComplex.mappingCone.triangle_obj₁] at hm
    convert hm using 1
    simp only [Units.smul_def]
    rfl
  have hs (ξ : Ext S.X₃ Y (n + 1)) :
      (((n + 1 : ℕ) : ℤ).negOnePow • ξ).hom =
        ((n + 1 : ℕ) : ℤ).negOnePow • ξ.hom :=
    map_zsmul_unit Ext.homAddEquiv _ ξ
  apply Ext.ext
  apply (cancel_mono ((DerivedCategory.Q.map I.ι')⟦((n + 1 : ℕ) : ℤ)⟧')).mp
  apply (cancel_epi (DerivedCategory.Q.map q)).mp
  calc
    _ = DerivedCategory.Q.map q ≫
        ShiftedHom.map (Cocycle.equivHomShift.symm x) DerivedCategory.Q := by
      rw [injectiveExt_rightRepresentative]
    _ = ((n + 1 : ℕ) : ℤ).negOnePow •
        (ShiftedHom.map (CochainComplex.mappingCone.triangle S'.f).mor₃ DerivedCategory.Q).comp
          (ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q) (by omega) := hm'
    _ = ((n + 1 : ℕ) : ℤ).negOnePow •
        ShiftedHom.comp (DerivedCategory.Q.map q ≫ hS.extClass.hom)
          ((I.extEquivCohomologyClass.symm (.mk z)).hom ≫
            (DerivedCategory.Q.map I.ι')⟦(n : ℤ)⟧') (by omega) := by
      rw [extClass_cone_representative, injectiveExt_rightRepresentative]
    _ = _ := by
      rw [hs, Ext.comp_hom]
      erw [Linear.units_smul_comp, Linear.comp_units_smul, shiftedHom_comp_postcompose]
      simp only [ShiftedHom.comp, Category.assoc]

end ClassicalFPP
