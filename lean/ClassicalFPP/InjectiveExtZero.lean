import ClassicalFPP.HomCocycleComposition
import ClassicalFPP.HomExtCocycleComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CochainComplex.HomComplex

namespace ClassicalFPP

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C] {X Y : C}

/-- The native injective Ext constructor in degree zero is the original
morphism when its representative factors through the actual coaugmentation. -/
theorem injectiveExtMk_zero_coaugmented (I : InjectiveResolution Y) (f : X ⟶ Y)
    (z : X ⟶ I.cocomplex.X 0) (hz : z ≫ I.cocomplex.d 0 1 = 0)
    (hι : f ≫ I.ι.f 0 = z) :
    I.extMk z 1 rfl hz = Ext.mk₀ f := by
  letI := HasDerivedCategory.standard C
  let α := injectiveResolutionExtCocycle I 0 z hz
  have hα : α = Cocycle.ofHom ((CochainComplex.singleFunctor C 0).map f ≫ I.ι') := by
    apply Cocycle.ext
    apply Cochain.ext₀
    intro p
    by_cases hp : p = 0
    · subst p
      simp [α, injectiveResolutionExtCocycle, Cocycle.fromSingleMk_coe,
        Cochain.fromSingleMk_v, Cocycle.ofHom_coe, Cochain.ofHom_v,
        HomologicalComplex.single_map_f_self, I.ι'_f_zero, CochainComplex.singleFunctor,
        CochainComplex.singleFunctors, Category.assoc, ← hι]
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp).eq_of_src _ _
  apply Ext.ext
  apply (cancel_mono ((DerivedCategory.Q.map I.ι')⟦(0 : ℤ)⟧')).mp
  change (I.extEquivCohomologyClass.symm (.mk α)).hom ≫
    (DerivedCategory.Q.map I.ι')⟦(0 : ℤ)⟧' = _
  erw [injectiveExt_rightRepresentative, hα, ← equivHomShift_mk₀,
    AddEquiv.symm_apply_apply, ShiftedHom.map_mk₀, Ext.mk₀_hom]
  erw [← ShiftedHom.comp_mk₀ _ 0 rfl (DerivedCategory.Q.map I.ι'),
    ShiftedHom.mk₀_comp_mk₀]
  simp only [Functor.map_comp]
  rfl

/-- The actual injective Hom--Ext isomorphism sends every cohomology cycle
to its native injective Ext class, including degree zero. -/
theorem injectiveHomologyIsoExt_apply_cycle (I : InjectiveResolution Y) (X : C) (n : ℕ)
    (z : (injectiveExtCochains (R := ℤ) I X).cycles n)
    (f : X ⟶ I.cocomplex.X n)
    (hz : (injectiveExtCochains (R := ℤ) I X).iCycles n z = f)
    (hf : f ≫ I.cocomplex.d n (n + 1) = 0) :
    (injectiveHomologyIsoExt (R := ℤ) I X n).hom
      ((injectiveExtCochains (R := ℤ) I X).homologyπ n z) =
        I.extMk f (n + 1) rfl hf := by
  cases n with
  | succ n => exact injectiveHomologyIsoExt_apply_cycle_succ I X n z f hz hf
  | zero =>
    obtain ⟨a, ha⟩ := KernelFork.IsLimit.lift' I.isLimitKernelFork f hf
    change a ≫ I.ι.f 0 = f at ha
    rw [injectiveHomologyIsoExt_apply_cycle_zero I X z a (hz.trans ha.symm)]
    exact (injectiveExtMk_zero_coaugmented I a f hf ha).symm

end ClassicalFPP
