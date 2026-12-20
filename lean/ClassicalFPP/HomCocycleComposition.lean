import ClassicalFPP.ExtConeRepresentative

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CochainComplex.HomComplex

namespace ClassicalFPP

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K L M : CochainComplex C ℤ} {a b c : ℤ}

/-- Composition of shifted morphisms is ordinary composition of their
integer Hom cocycles, with no additional sign. -/
theorem equivHomShift_comp_cochain
    (f : ShiftedHom K L a) (g : ShiftedHom L M b) (h : b + a = c) :
    (Cocycle.equivHomShift (f.comp g h) : Cochain K M c) =
      (Cocycle.equivHomShift f : Cochain K L a).comp
        (Cocycle.equivHomShift g : Cochain L M b) (by omega) := by
  ext p q hpq
  subst q
  rw [Cochain.comp_v _ _ _ p (p + a) (p + c) rfl (by omega)]
  simp only [Cocycle.equivHomShift_apply, Cocycle.rightUnshift_coe,
    Cochain.rightUnshift_v _ _ _ _ _ _ _ (add_zero p),
    Cochain.rightUnshift_v _ _ _ _ _ _ _ (add_zero (p + a)),
    Cocycle.ofHom_coe, Cochain.ofHom_v, ShiftedHom.comp, HomologicalComplex.comp_f,
    CochainComplex.shiftFunctor_map_f', CochainComplex.shiftFunctorAdd'_inv_app_f',
    CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq,
    eqToIso.hom, Category.assoc]
  subst c
  erw [Category.comp_id, Category.id_comp]

/-- The ordinary morphism and its shifted degree-zero form determine the
same actual Hom cocycle. -/
theorem equivHomShift_mk₀ (f : K ⟶ L) :
    Cocycle.equivHomShift (ShiftedHom.mk₀ 0 rfl f) = Cocycle.ofHom f := by
  apply Cocycle.ext
  apply Cochain.ext₀
  intro p
  simp [Cocycle.equivHomShift_apply, Cocycle.rightUnshift_coe,
    Cochain.rightUnshift_v _ _ _ _ _ _ _ (add_zero p), Cocycle.ofHom_coe,
    Cochain.ofHom_v, ShiftedHom.mk₀, CategoryTheory.shiftFunctorZero',
    CochainComplex.shiftFunctorZero_inv_app_f, CochainComplex.shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq, eqToIso.hom]

end ClassicalFPP
