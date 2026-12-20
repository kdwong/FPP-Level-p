import ClassicalFPP.RightDerivedProjection

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ClassicalFPP.HomologyComparison

variable {C D : Type*} [Category* C] [Category* D]
  [HasZeroMorphisms C] [HasZeroMorphisms D]
  (S : ShortComplex C) [S.HasHomology]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical exact-functor comparison sends a cycle class to the class
of its image under the canonical cycle comparison. -/
theorem map_homology_cycles :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  let h := S.homologyData.left
  rw [h.mapHomologyIso_eq F, h.mapCyclesIso_eq F]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [(h.map F).homologyπ_comp_homologyIso_hom_assoc]
  change (h.map F).cyclesIso.hom ≫ F.map h.π ≫ F.map h.homologyIso.inv = _
  rw [← F.map_comp, h.π_comp_homologyIso_inv, F.map_comp]

/-- The inverse exact-functor comparison has the same cycle-class formula. -/
theorem map_homology_cycles_inv :
    F.map S.homologyπ ≫ (S.mapHomologyIso F).inv =
      (S.mapCyclesIso F).inv ≫ (S.map F).homologyπ := by
  apply (cancel_epi (S.mapCyclesIso F).hom).mp
  rw [← Category.assoc, ← map_homology_cycles S F, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

end HomologyComparison

variable {A B M : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  [Category* M] [Abelian M] {ι : Type*} {s : ComplexShape ι}
  {Γ : A ⥤ B} [Γ.Additive] {F : B ⥤ M} {L : A ⥤ M}
  [F.Additive] [L.Additive] [F.PreservesHomology]
  (I : HomologicalComplex A s) (n : ι)

local notation "K" => Functor.obj (Functor.mapHomologicalComplex Γ s) I
local notation "N" => Functor.obj (Functor.mapHomologicalComplex L s) I

set_option backward.isDefEq.respectTransparency false in
/-- The actual comparison of functors on homology is computed by the
canonical mapped cycle followed by the given termwise natural isomorphism. -/
theorem homologyComparisonIso_cycles {Y : B} (e : Y ≅ (K).homology n) (η : Γ ⋙ F ≅ L) :
    F.map ((K).homologyπ n ≫ e.inv) ≫ (homologyComparisonIso I n e η).hom =
      (((K).sc n).mapCyclesIso F).inv ≫
        HomologicalComplex.cyclesMap
          ((Functor.mapHomologicalComplexCompIso η s).app I).hom n ≫ (N).homologyπ n := by
  let E := (Functor.mapHomologicalComplexCompIso η s).app I
  change F.map ((K).homologyπ n ≫ e.inv) ≫ F.map e.hom ≫
    (((K).sc n).mapHomologyIso F).inv ≫ HomologicalComplex.homologyMap E.hom n = _
  rw [← F.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hc : F.map ((K).homologyπ n) ≫ (((K).sc n).mapHomologyIso F).inv =
      (((K).sc n).mapCyclesIso F).inv ≫
        (((F).mapHomologicalComplex s).obj (K)).homologyπ n := by
    convert HomologyComparison.map_homology_cycles_inv ((K).sc n) F using 1 <;> rfl
  rw [reassoc_of% hc, ← HomologicalComplex.homologyπ_naturality]
  rfl

end ClassicalFPP
