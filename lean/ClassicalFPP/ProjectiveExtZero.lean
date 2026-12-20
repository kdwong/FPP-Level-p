import ClassicalFPP.ResolutionExt
import ClassicalFPP.HomExtCocycleComparison
import ClassicalFPP.HomCocycleComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CochainComplex.HomComplex

namespace ClassicalFPP

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : C}

/-- The native projective Ext constructor in degree zero is the original
morphism whenever its representative factors through the actual augmentation. -/
theorem projectiveExtMk_zero_augmented [HasDerivedCategory.{w} C] [HasExt.{v} C]
    (P : ProjectiveResolution X) (f : X ⟶ Y)
    (z : P.complex.X 0 ⟶ Y) (hz : P.complex.d 1 0 ≫ z = 0)
    (hπ : P.π.f 0 ≫ f = z) :
    P.extMk z 1 rfl hz = Ext.mk₀ f := by
  let α := projectiveResolutionExtCocycle P 0 z hz
  have hα : α = Cocycle.ofHom (P.π' ≫ (CochainComplex.singleFunctor C 0).map f) := by
    apply Cocycle.ext
    apply Cochain.ext₀
    intro p
    by_cases hp : p = 0
    · subst p
      simp [α, projectiveResolutionExtCocycle, Cocycle.toSingleMk_coe,
        Cochain.toSingleMk_v, Cocycle.ofHom_coe, Cochain.ofHom_v,
        HomologicalComplex.single_map_f_self, P.π'_f_zero, CochainComplex.singleFunctor,
        CochainComplex.singleFunctors, Category.assoc, ← hπ]
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp).eq_of_tgt _ _
  apply Ext.ext
  apply (cancel_epi (DerivedCategory.Q.map P.π')).mp
  change DerivedCategory.Q.map P.π' ≫
    (P.extEquivCohomologyClass.symm (.mk α)).hom = _
  erw [projectiveExt_leftRepresentative, hα, ← equivHomShift_mk₀,
    AddEquiv.symm_apply_apply, ShiftedHom.map_mk₀, Ext.mk₀_hom]
  simp only [ShiftedHom.mk₀, Functor.map_comp, Category.assoc]
  rfl

/-- The actual projective Hom--Ext isomorphism over any scalar ring sends
every cohomology cycle to its native Ext class, including degree zero. -/
theorem projectiveHomologyIsoExt_apply_cycle_linear {k : Type*} [Ring k] [Linear k C]
    [HasExt.{v} C]
    (P : ProjectiveResolution X) (Y : C) (n : ℕ)
    (z : (P.complex.linearYonedaObj k Y).cycles n)
    (f : P.complex.X n ⟶ Y)
    (hz : (P.complex.linearYonedaObj k Y).iCycles n z = f)
    (hf : P.complex.d (n + 1) n ≫ f = 0) :
    (projectiveHomologyIsoExt (R := k) P Y n).hom
      ((P.complex.linearYonedaObj k Y).homologyπ n z) =
        P.extMk f (n + 1) rfl hf := by
  cases n with
  | succ n => exact projectiveHomologyIsoExt_apply_cycle_succ P Y n z f hz hf
  | zero =>
    letI := HasDerivedCategory.standard C
    obtain ⟨a, ha⟩ := CokernelCofork.IsColimit.desc' P.isColimitCokernelCofork f hf
    change P.π.f 0 ≫ a = f at ha
    rw [projectiveHomologyIsoExt_apply_cycle_zero P Y z a (hz.trans ha.symm)]
    exact (projectiveExtMk_zero_augmented P a f hf ha).symm

/-- The actual projective Hom--Ext isomorphism sends every cohomology
cycle to its native projective Ext class, also in degree zero. -/
theorem projectiveHomologyIsoExt_apply_cycle [HasExt.{v} C]
    (P : ProjectiveResolution X) (Y : C) (n : ℕ)
    (z : (P.complex.linearYonedaObj ℤ Y).cycles n)
    (f : P.complex.X n ⟶ Y)
    (hz : (P.complex.linearYonedaObj ℤ Y).iCycles n z = f)
    (hf : P.complex.d (n + 1) n ≫ f = 0) :
    (projectiveHomologyIsoExt (R := ℤ) P Y n).hom
      ((P.complex.linearYonedaObj ℤ Y).homologyπ n z) =
        P.extMk f (n + 1) rfl hf :=
  projectiveHomologyIsoExt_apply_cycle_linear P Y n z f hz hf

end ClassicalFPP
