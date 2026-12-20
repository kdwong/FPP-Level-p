import ClassicalFPP.ExactFunctorExtRepresentatives

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex.HomComplex

namespace ClassicalFPP

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- Equality after passage to the derived category is represented by a
homotopy when the source complex is K-projective. -/
theorem homotopy_of_derived_map_eq_of_isKProjective
    {K L : CochainComplex C ℤ} [K.IsKProjective] {f g : K ⟶ L}
    (h : DerivedCategory.Q.map f = DerivedCategory.Q.map g) : Nonempty (Homotopy f g) := by
  have hh : (HomotopyCategory.quotient C _).map f = (HomotopyCategory.quotient C _).map g := by
    apply (CochainComplex.IsKProjective.Qh_map_bijective K
      ((HomotopyCategory.quotient C _).obj L)).injective
    apply (cancel_mono ((DerivedCategory.quotientCompQhIso C).hom.app L)).mp
    rw [DerivedCategory.quotientCompQhIso_hom_naturality,
      DerivedCategory.quotientCompQhIso_hom_naturality, h]
  exact ⟨HomotopyCategory.homotopyOfEq f g hh⟩

local notation "Q" => DerivedCategory.Q (C := C)

private theorem shifted_map_precomp {A B D : CochainComplex C ℤ} {n : ℤ}
    (a : A ⟶ B) (f : ShiftedHom B D n) :
    ShiftedHom.map (a ≫ f) (Q) = (Q).map a ≫ ShiftedHom.map f (Q) := by
  rw [← ShiftedHom.mk₀_comp 0 rfl a, ShiftedHom.map_comp,
    ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp]

private theorem shifted_map_postcomp {A B D : CochainComplex C ℤ} {n : ℤ}
    (f : ShiftedHom A B n) (a : B ⟶ D) :
    ShiftedHom.map (f ≫ a⟦n⟧') (Q) = ShiftedHom.map f (Q) ≫ ((Q).map a)⟦n⟧' := by
  rw [← ShiftedHom.comp_mk₀ f 0 rfl a, ShiftedHom.map_comp,
    ShiftedHom.map_mk₀, ShiftedHom.comp_mk₀]

universe w

variable [HasExt.{w} C] {X Y : C} (P : ProjectiveResolution X) (I : InjectiveResolution Y) (n : ℕ)
  (f : Cocycle P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) n)
  (g : Cocycle ((CochainComplex.singleFunctor C 0).obj X) I.cochainComplex n)

local notation "f̂" => Cocycle.equivHomShift.symm f
local notation "ĝ" => Cocycle.equivHomShift.symm g

set_option backward.isDefEq.respectTransparency false in
/-- The projective and injective cocycles represent the same native Ext
class precisely when their augmented representatives agree after localization. -/
theorem projective_injective_ext_eq_iff :
    P.extEquivCohomologyClass.symm (.mk f) = I.extEquivCohomologyClass.symm (.mk g) ↔
      ShiftedHom.map (f̂) (Q) ≫ ((Q).map I.ι')⟦(n : ℤ)⟧' =
        (Q).map P.π' ≫ ShiftedHom.map (ĝ) (Q) := by
  have hp := projectiveExt_leftRepresentative P f
  have hi := injectiveExt_rightRepresentative I g
  constructor
  · intro h
    rw [← hp, h, Category.assoc, hi]
  · intro h
    apply Ext.ext
    apply (cancel_epi ((Q).map P.π')).mp
    apply (cancel_mono (((Q).map I.ι')⟦(n : ℤ)⟧')).mp
    rw [hp, Category.assoc, hi]
    exact h

set_option backward.isDefEq.respectTransparency false in
/-- The native projective--injective Ext comparison is exactly compatibility
of the augmented cocycles up to homotopy, in every degree. -/
theorem projective_injective_ext_eq_iff_homotopy :
    P.extEquivCohomologyClass.symm (.mk f) = I.extEquivCohomologyClass.symm (.mk g) ↔
      Nonempty (Homotopy ((f̂) ≫ I.ι'⟦(n : ℤ)⟧') (P.π' ≫ (ĝ))) := by
  rw [projective_injective_ext_eq_iff]
  constructor
  · intro h
    have hs : ShiftedHom.map ((f̂) ≫ I.ι'⟦(n : ℤ)⟧') (Q) =
        ShiftedHom.map (P.π' ≫ (ĝ)) (Q) := by
      rw [shifted_map_postcomp, shifted_map_precomp]
      exact h
    apply homotopy_of_derived_map_eq_of_isKProjective
    apply (cancel_mono (((Q).commShiftIso (n : ℤ)).hom.app I.cochainComplex)).mp
    exact hs
  · rintro ⟨h⟩
    have hq := DerivedCategory.Q_map_eq_of_homotopy C h
    have hs : ShiftedHom.map ((f̂) ≫ I.ι'⟦(n : ℤ)⟧') (Q) =
        ShiftedHom.map (P.π' ≫ (ĝ)) (Q) := by
      exact congrArg (· ≫ (((Q).commShiftIso (n : ℤ)).hom.app I.cochainComplex)) hq
    rw [shifted_map_postcomp, shifted_map_precomp] at hs
    exact hs

/-- Every injective cocycle admits a projective representative of the same
Ext class whose two augmented representatives are homotopic. -/
theorem exists_projective_cocycle_of_injective :
    ∃ f₀ : Cocycle P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) n,
      P.extEquivCohomologyClass.symm (.mk f₀) = I.extEquivCohomologyClass.symm (.mk g) ∧
      Nonempty (Homotopy ((Cocycle.equivHomShift.symm f₀) ≫ I.ι'⟦(n : ℤ)⟧') (P.π' ≫ (ĝ))) := by
  let e := I.extEquivCohomologyClass.symm (.mk g)
  obtain ⟨f₀, hf⟩ := CohomologyClass.mk_surjective (P.extEquivCohomologyClass e)
  have he : P.extEquivCohomologyClass.symm (.mk f₀) = e := by
    rw [hf, Equiv.symm_apply_apply]
  exact ⟨f₀, he, (projective_injective_ext_eq_iff_homotopy P I n f₀ g).mp he⟩

end ClassicalFPP
