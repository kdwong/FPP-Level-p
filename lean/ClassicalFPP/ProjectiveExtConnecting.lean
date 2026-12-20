import ClassicalFPP.ConeCocycleConnecting

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Abelian CochainComplex.HomComplex

namespace ClassicalFPP

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasExt.{v} C] {X : C}

/-- Composition with the actual short-exact Ext class is represented by
the negative first component of an actual projective cone lift. -/
theorem projectiveExt_comp_extClass_of_cone (P : ProjectiveResolution X)
    (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ)
    (z : Cocycle P.cochainComplex ((CochainComplex.singleFunctor C 0).obj S.X₃) (n : ℤ))
    (α : Cocycle P.cochainComplex ((CochainComplex.singleFunctor C 0).obj S.X₁) ((n + 1 : ℕ) : ℤ))
    (β : Cochain P.cochainComplex ((CochainComplex.singleFunctor C 0).obj S.X₂) (n : ℤ))
    (he : δ (n : ℤ) ((n + 1 : ℕ) : ℤ) β +
      α.1.comp (Cochain.ofHom ((CochainComplex.singleFunctor C 0).map S.f)) (add_zero _) = 0)
    (hz : β.comp (Cochain.ofHom ((CochainComplex.singleFunctor C 0).map S.g)) (add_zero _) = z.1) :
    (P.extEquivCohomologyClass.symm (.mk z)).comp hS.extClass rfl =
      P.extEquivCohomologyClass.symm (.mk (-α)) := by
  letI := HasDerivedCategory.standard C
  let S' := S.map (CochainComplex.singleFunctor C 0)
  let q := CochainComplex.mappingCone.descShortComplex S'
  let w := CochainComplex.mappingCone.liftCocycle S'.f α β (by omega) he
  have hw : w.postcomp q = z :=
    mappingCone_liftCocycle_postcomp_desc S' α β (by omega) he z hz
  have hw' : ShiftedHom.map (Cocycle.equivHomShift.symm w) DerivedCategory.Q ≫
      (DerivedCategory.Q.map q)⟦(n : ℤ)⟧' =
        ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q := by
    have h := congrArg
      (fun z ↦ ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q) hw
    rw [Cocycle.equivHomShift_symm_postcomp,
      ← ShiftedHom.comp_mk₀ _ 0 rfl q, ShiftedHom.map_comp,
      ShiftedHom.map_mk₀, ShiftedHom.comp_mk₀] at h
    exact h
  apply Ext.ext
  apply (cancel_epi (DerivedCategory.Q.map P.π')).mp
  calc
    _ = (ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q).comp
        hS.extClass.hom (by omega) := by
      rw [Ext.comp_hom]
      simp only [ShiftedHom.comp, ← Category.assoc, projectiveExt_leftRepresentative]
    _ = ShiftedHom.comp (ShiftedHom.map (Cocycle.equivHomShift.symm w) DerivedCategory.Q ≫
        (DerivedCategory.Q.map q)⟦(n : ℤ)⟧') hS.extClass.hom (by omega) := by rw [hw']
    _ = (ShiftedHom.map (Cocycle.equivHomShift.symm w) DerivedCategory.Q).comp
        (DerivedCategory.Q.map q ≫ hS.extClass.hom) (by omega) := by
      simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc]
    _ = (ShiftedHom.map (Cocycle.equivHomShift.symm w) DerivedCategory.Q).comp
        (ShiftedHom.map (CochainComplex.mappingCone.triangle S'.f).mor₃ DerivedCategory.Q)
        (by omega) := by rw [extClass_cone_representative]
    _ = ShiftedHom.map
        (ShiftedHom.comp (Cocycle.equivHomShift.symm w)
          (CochainComplex.mappingCone.triangle S'.f).mor₃ (by omega)) DerivedCategory.Q :=
      (ShiftedHom.map_comp _ _ _ _).symm
    _ = ShiftedHom.map (Cocycle.equivHomShift.symm (-α)) DerivedCategory.Q := by
      rw [mappingCone_liftCocycle_comp_triangle]
      rfl
    _ = _ := (projectiveExt_leftRepresentative P (-α)).symm

end ClassicalFPP
