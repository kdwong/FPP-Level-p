import Mathlib.CategoryTheory.Adjunction.Unique

/-! The evaluation equation for the canonical comparison of right adjoints. -/

noncomputable section
open CategoryTheory

namespace ClassicalFPP.ABPTV

variable {C D C' D' : Type*}
  [Category* C] [Category* D] [Category* C'] [Category* D']
  {L : D ⥤ C} {R : C ⥤ D} {L' : D' ⥤ C'} {R' : C' ⥤ D'}
  {T : D' ⥤ D} {A : D ⥤ D'} {S : C' ⥤ C} {B : C ⥤ C'}
  (a : L ⊣ R) (a' : L' ⊣ R') (u : T ⊣ A) (v : S ⊣ B)
  (e : T ⋙ L ≅ L' ⋙ S)

/-- The comparison is the unique transformation carrying evaluation for the
second adjunction to evaluation for the first via the given restriction isomorphism. -/
theorem rightComparison_counit (X : C) :
    S.map (L'.map ((Adjunction.rightAdjointUniq
        ((u.comp a).ofNatIsoLeft e) (a'.comp v)).hom.app X) ≫
        a'.counit.app (B.obj X)) ≫ v.counit.app X =
      e.inv.app (A.obj (R.obj X)) ≫ L.map (u.counit.app (R.obj X)) ≫ a.counit.app X := by
  have hc := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app
    ((u.comp a).ofNatIsoLeft e) (a'.comp v) X
  rw [← Adjunction.homEquiv_symm_id _ X, Adjunction.homEquiv_ofNatIsoLeft_symm_apply,
    Adjunction.comp_homEquiv, Adjunction.comp_homEquiv] at hc
  simp only [Equiv.symm_trans_apply,
    Adjunction.homEquiv_counit, Functor.map_id, Category.id_comp] at hc
  exact hc

/-- In the case of equivalences the comparison is expressed solely in
terms of the forward unit maps and the forward restriction comparison. -/
theorem comparison_counit_of_equivalences (D₀ : D ≌ D') (C₀ : C ≌ C')
    (η : D₀.inverse ⋙ L ≅ L' ⋙ C₀.inverse) (X : C) :
    L.map (D₀.unitIso.hom.app (R.obj X)) ≫ η.hom.app (D₀.functor.obj (R.obj X)) ≫
      C₀.inverse.map (L'.map ((Adjunction.rightAdjointUniq
        ((D₀.symm.toAdjunction.comp a).ofNatIsoLeft η)
        (a'.comp C₀.symm.toAdjunction)).hom.app X) ≫ a'.counit.app (C₀.functor.obj X)) =
    a.counit.app X ≫ C₀.unitIso.hom.app X := by
  have hc : C₀.inverse.map (L'.map ((Adjunction.rightAdjointUniq
        ((D₀.symm.toAdjunction.comp a).ofNatIsoLeft η)
        (a'.comp C₀.symm.toAdjunction)).hom.app X) ≫ a'.counit.app (C₀.functor.obj X)) ≫
      C₀.unitIso.inv.app X = η.inv.app (D₀.functor.obj (R.obj X)) ≫
        L.map (D₀.unitIso.inv.app (R.obj X)) ≫ a.counit.app X :=
    rightComparison_counit a a' D₀.symm.toAdjunction C₀.symm.toAdjunction η X
  apply (cancel_mono (C₀.unitIso.inv.app X)).mp
  rw [Category.assoc, Category.assoc, hc, Iso.hom_inv_id_app_assoc,
    ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id,
    Category.id_comp, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

end ClassicalFPP.ABPTV
