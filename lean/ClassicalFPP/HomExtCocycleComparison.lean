import ClassicalFPP.ResolutionExt
import ClassicalFPP.ProjectiveInjectiveExtComparison

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex.HomComplex

namespace ClassicalFPP

universe u v t

variable {R : Type t} [Ring R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
  [HasDerivedCategory C] [HasExt.{v} C] {X Y : C}

/-- The native extended cocycle of a projective-resolution cocycle. -/
abbrev projectiveResolutionExtCocycle (P : ProjectiveResolution X) (n : ℕ)
    (f : P.complex.X n ⟶ Y) (hf : P.complex.d (n + 1) n ≫ f = 0) :
    Cocycle P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) n :=
  Cocycle.toSingleMk ((P.cochainComplexXIso (-(n : ℤ)) n rfl).hom ≫ f) (by simp)
    (-(n + 1 : ℤ)) (by omega)
    (by
      rw [P.cochainComplex_d (-(n + 1 : ℤ)) (-(n : ℤ)) (n + 1) n (by simp) rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, hf, comp_zero])

/-- The native extended cocycle of an injective-resolution cocycle. -/
abbrev injectiveResolutionExtCocycle (I : InjectiveResolution Y) (n : ℕ)
    (g : X ⟶ I.cocomplex.X n) (hg : g ≫ I.cocomplex.d n (n + 1) = 0) :
    Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex n :=
  Cocycle.fromSingleMk (g ≫ (I.cochainComplexXIso n n rfl).inv) (zero_add _)
    (n + 1) (by omega)
    (by
      rw [I.cochainComplex_d (n : ℤ) (n + 1 : ℤ) n (n + 1) rfl (by simp)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hg, zero_comp])

set_option backward.isDefEq.respectTransparency false in
/-- Equality under the actual positive-degree projective and injective
Hom--Ext isomorphisms is compatibility of their augmented cocycles up to homotopy. -/
theorem homExt_comparison_eq_iff_homotopy_succ (P : ProjectiveResolution X)
    (I : InjectiveResolution Y) (n : ℕ)
    (z : (P.complex.linearYonedaObj R Y).cycles (n + 1))
    (w : (injectiveExtCochains (R := R) I X).cycles (n + 1))
    (f : P.complex.X (n + 1) ⟶ Y) (g : X ⟶ I.cocomplex.X (n + 1))
    (hz : (P.complex.linearYonedaObj R Y).iCycles (n + 1) z = f)
    (hw : (injectiveExtCochains (R := R) I X).iCycles (n + 1) w = g)
    (hf : P.complex.d (n + 2) (n + 1) ≫ f = 0)
    (hg : g ≫ I.cocomplex.d (n + 1) (n + 2) = 0) :
    (projectiveHomologyIsoExt P Y (n + 1)).hom
        ((P.complex.linearYonedaObj R Y).homologyπ (n + 1) z) =
      (injectiveHomologyIsoExt I X (n + 1)).hom
        ((injectiveExtCochains (R := R) I X).homologyπ (n + 1) w) ↔
    Nonempty (Homotopy
      ((Cocycle.equivHomShift.symm (projectiveResolutionExtCocycle P (n + 1) f hf)) ≫ I.ι'⟦(n + 1 : ℤ)⟧')
      (P.π' ≫ Cocycle.equivHomShift.symm (injectiveResolutionExtCocycle I (n + 1) g hg))) := by
  rw [projectiveHomologyIsoExt_apply_cycle_succ P Y n z f hz hf,
    injectiveHomologyIsoExt_apply_cycle_succ I X n w g hw hg]
  exact projective_injective_ext_eq_iff_homotopy P I (n + 1)
    (projectiveResolutionExtCocycle P (n + 1) f hf) (injectiveResolutionExtCocycle I (n + 1) g hg)

/-- In degree zero the actual Hom--Ext comparison is equality of the
underlying morphisms, including the two specified augmentation factorizations. -/
theorem homExt_comparison_eq_iff_zero (P : ProjectiveResolution X) (I : InjectiveResolution Y)
    (z : (P.complex.linearYonedaObj R Y).cycles 0)
    (w : (injectiveExtCochains (R := R) I X).cycles 0) (f g : X ⟶ Y)
    (hz : (P.complex.linearYonedaObj R Y).iCycles 0 z = P.π.f 0 ≫ f)
    (hw : (injectiveExtCochains (R := R) I X).iCycles 0 w = g ≫ I.ι.f 0) :
    (projectiveHomologyIsoExt P Y 0).hom ((P.complex.linearYonedaObj R Y).homologyπ 0 z) =
      (injectiveHomologyIsoExt I X 0).hom ((injectiveExtCochains (R := R) I X).homologyπ 0 w) ↔ f = g := by
  rw [projectiveHomologyIsoExt_apply_cycle_zero P Y z f hz,
    injectiveHomologyIsoExt_apply_cycle_zero I X w g hw]
  exact (Abelian.Ext.linearEquiv₀ (R := R)).symm.injective.eq_iff

end ClassicalFPP
