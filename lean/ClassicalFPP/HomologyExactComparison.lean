import Mathlib.Algebra.Homology.Opposite
import ClassicalFPP.MapHomologyComposition
import Mathlib.CategoryTheory.Abelian.Exact

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ClassicalFPP.HomologyComparison

variable {C D : Type*} [Category* C] [Category* D]
  [HasZeroMorphisms C] [HasZeroMorphisms D]

open ShortComplex

set_option backward.isDefEq.respectTransparency false in
private theorem homologyOpIso_hom_eq (S : ShortComplex C) [S.HasHomology]
    (h : S.RightHomologyData) :
    S.homologyOpIso.hom = h.op.homologyIso.hom ≫ h.homologyIso.hom.op := by
  have hr : h.rightHomologyIso.inv.op =
      leftHomologyMap' (𝟙 S.op) S.rightHomologyData.op h.op := by
    have hm := rightHomologyMap'_op (𝟙 S) h S.rightHomologyData
    rw [opMap_id] at hm
    exact hm
  have hl : h.op.leftHomologyIso.hom = S.leftHomologyOpIso.hom ≫ h.rightHomologyIso.inv.op := by
    rw [hr]
    change leftHomologyMap' (𝟙 S.op) S.op.leftHomologyData h.op =
      leftHomologyMap' (𝟙 S.op) S.op.leftHomologyData S.rightHomologyData.op ≫ _
    rw [← leftHomologyMap'_comp, Category.id_comp]
  change S.op.leftHomologyIso.inv ≫ S.leftHomologyOpIso.hom ≫ S.rightHomologyIso.inv.op =
    (S.op.leftHomologyIso.inv ≫ h.op.leftHomologyIso.hom) ≫
      (S.rightHomologyIso.inv ≫ h.rightHomologyIso.hom).op
  rw [hl, op_comp]
  simp only [Category.assoc, ← op_comp, Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical exact duality comparison restricts a dual cycle to ordinary
cycles by pulling its homology functional back along the cycle-class map. -/
theorem dual_homology_cycles (S : ShortComplex C) [S.HasHomology]
    (F : Cᵒᵖ ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology] :
    (S.op.map F).homologyπ ≫ (S.op.mapHomologyIso F).hom ≫
      F.map S.homologyOpIso.hom ≫ F.map S.homologyπ.op =
        (S.op.map F).iCycles ≫ F.map S.iCycles.op := by
  let h := S.homologyData.right
  have hc : S.homologyπ ≫ h.homologyIso.hom ≫ h.ι = S.iCycles ≫ h.p := by
    rw [h.homologyIso_hom_comp_ι, ← Category.assoc, S.homology_π_ι,
      Category.assoc, h.pOpcycles_comp_opcyclesIso_hom]
  have he : F.map h.ι.op ≫ F.map h.homologyIso.hom.op ≫ F.map S.homologyπ.op =
      F.map h.p.op ≫ F.map S.iCycles.op := by
    calc
      _ = F.map (S.homologyπ ≫ h.homologyIso.hom ≫ h.ι).op := by
        simp only [op_comp, F.map_comp, Category.assoc]
      _ = F.map (S.iCycles ≫ h.p).op := congrArg (fun f ↦ F.map f.op) hc
      _ = _ := by rw [op_comp, F.map_comp]
  rw [h.op.mapHomologyIso_eq F, homologyOpIso_hom_eq S h]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, F.map_comp, Category.assoc]
  have hcancel : F.map h.op.homologyIso.inv ≫ F.map h.op.homologyIso.hom = 𝟙 _ := by
    rw [← F.map_comp, Iso.inv_hom_id, F.map_id]
  rw [reassoc_of% hcancel,
    (h.op.map F).homologyπ_comp_homologyIso_hom_assoc]
  change (h.op.map F).cyclesIso.hom ≫ F.map h.ι.op ≫
    F.map h.homologyIso.hom.op ≫ F.map S.homologyπ.op = _
  rw [he, ← Category.assoc]
  exact congrArg (· ≫ F.map S.iCycles.op) (h.op.map F).cyclesIso_hom_comp_i

set_option backward.isDefEq.respectTransparency false in
/-- Transport to the opposite category commutes with the homology comparison
for a functor preserving homology. -/
theorem mapHomologyIso_op_hom (S : ShortComplex C) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [F.op.PreservesZeroMorphisms]
    [S.HasHomology] [(S.map F).HasHomology]
    [(S.op.map F.op).HasHomology] [F.PreservesLeftHomologyOf S]
    [F.PreservesRightHomologyOf S] [F.op.PreservesLeftHomologyOf S.op] :
    (S.op.mapHomologyIso F.op).hom ≫ F.op.map S.homologyOpIso.hom =
      (S.map F).homologyOpIso.hom ≫ (S.mapHomologyIso F).inv.op := by
  let h := S.homologyData.right
  let T := S.op.map F.op
  let h₁ := h.op.map F.op
  let h₂ : T.LeftHomologyData := (h.map F).op
  let e : LeftHomologyMapData (𝟙 T) h₁ h₂ :=
    { φK := 𝟙 _
      φH := 𝟙 _
      commi := by rw [id_τ₂, Category.id_comp, Category.comp_id]; rfl
      commf' := by
        rw [id_τ₁, Category.comp_id, Category.id_comp]
        exact (cancel_mono h₂.i).mp (h₁.f'_i.trans h₂.f'_i.symm)
      commπ := by rw [Category.comp_id, Category.id_comp]; rfl }
  have hm := LeftHomologyData.leftHomologyIso_hom_naturality (𝟙 T) h₁ h₂
  rw [e.leftHomologyMap'_eq, homologyMap_id, Category.id_comp] at hm
  have he : h₁.homologyIso.hom = h₂.homologyIso.hom :=
    (Category.comp_id _).symm.trans hm
  rw [h.op.mapHomologyIso_eq,
    ← ShortComplex.mapHomologyIso'_eq_mapHomologyIso, h.mapHomologyIso'_eq,
    homologyOpIso_hom_eq S h, homologyOpIso_hom_eq (S.map F) (h.map F)]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, op_comp, Category.assoc]
  change h₁.homologyIso.hom ≫ _ = _
  rw [he]
  simp only [← F.op.map_comp, Iso.inv_hom_id_assoc]
  let a := (h.map F).homologyIso
  let b := F.map h.homologyIso.hom
  have hc : a.hom.op ≫ (b ≫ a.inv).op = b.op := by
    change ((b ≫ a.inv) ≫ a.hom).op = b.op
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change h₂.homologyIso.hom ≫ b.op =
    h₂.homologyIso.hom ≫ a.hom.op ≫ (b ≫ a.inv).op
  rw [hc]

section Dual

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

theorem preservesHomology_op (F : A ⥤ B) [F.PreservesZeroMorphisms]
    [F.op.PreservesZeroMorphisms] [F.PreservesHomology] : F.op.PreservesHomology :=
  Functor.preservesHomology_of_map_exact F.op (fun S h ↦
    ((S.unop.map F).exact_op_iff).mpr ((((S.unop).exact_op_iff).mp h).map F))

set_option backward.isDefEq.respectTransparency false in
/-- A natural comparison between exact duality functors commutes with their
canonical comparisons on homology after exact restriction. -/
theorem dual_homology_restriction (S : ShortComplex A) (R : A ⥤ B)
    (H : Aᵒᵖ ⥤ A) (L : Bᵒᵖ ⥤ B)
    [R.PreservesZeroMorphisms] [R.op.PreservesZeroMorphisms]
    [H.PreservesZeroMorphisms] [L.PreservesZeroMorphisms]
    [R.PreservesHomology] [R.op.PreservesHomology]
    [H.PreservesHomology] [L.PreservesHomology] (η : H ⋙ R ≅ R.op ⋙ L) :
    R.map (H.map S.homologyOpIso.inv ≫ (S.op.mapHomologyIso H).inv) ≫
      ((S.op.map H).mapHomologyIso R).inv ≫
      homologyMap (S.op.mapNatTrans η.hom) =
    η.hom.app (Opposite.op S.homology) ≫ L.map (S.mapHomologyIso R).hom.op ≫
      L.map (S.map R).homologyOpIso.inv ≫ ((S.map R).op.mapHomologyIso L).inv := by
  let _ := preservesHomology_comp H R
  let _ := preservesHomology_comp R.op L
  let T := S.op
  let a := T.mapHomologyIso (H ⋙ R)
  let b := T.mapHomologyIso (R.op ⋙ L)
  let d := S.mapHomologyIso R
  let q := S.homologyOpIso
  let q' := (S.map R).homologyOpIso
  have ha : R.map (T.mapHomologyIso H).inv ≫ ((T.map H).mapHomologyIso R).inv =
      a.inv := by
    have h : a = ((T.map H).mapHomologyIso R) ≪≫ R.mapIso (T.mapHomologyIso H) :=
      Iso.ext (mapHomologyIso_comp_hom T H R)
    exact (congrArg Iso.inv h).symm
  have hb : b.inv = L.map (T.mapHomologyIso R.op).inv ≫ ((T.map R.op).mapHomologyIso L).inv := by
    have h : b = ((T.map R.op).mapHomologyIso L) ≪≫ L.mapIso (T.mapHomologyIso R.op) :=
      Iso.ext (mapHomologyIso_comp_hom T R.op L)
    exact congrArg Iso.inv h
  have hq : R.op.map q.inv ≫ (T.mapHomologyIso R.op).inv = d.hom.op ≫ q'.inv := by
    have h : (T.mapHomologyIso R.op) ≪≫ R.op.mapIso q = q' ≪≫ d.symm.op :=
      Iso.ext (mapHomologyIso_op_hom S R)
    exact congrArg Iso.inv h
  have hm : a.inv ≫ homologyMap (T.mapNatTrans η.hom) = η.hom.app T.homology ≫ b.inv := by
    rw [homologyMap_mapNatTrans T η.hom]
    exact a.inv_hom_id_assoc _
  have hn : (H ⋙ R).map q.inv ≫ η.hom.app T.homology =
      η.hom.app (Opposite.op S.homology) ≫ (R.op ⋙ L).map q.inv :=
    η.hom.naturality q.inv
  rw [R.map_comp, Category.assoc, ← Category.assoc _ ((T.map H).mapHomologyIso R).inv, ha]
  change (H ⋙ R).map q.inv ≫ a.inv ≫ _ = _
  rw [hm, ← Category.assoc, hn, Category.assoc, hb]
  change η.hom.app (Opposite.op S.homology) ≫
      L.map (R.op.map q.inv) ≫ L.map (T.mapHomologyIso R.op).inv ≫ _ = _
  rw [← Functor.map_comp_assoc, hq, Functor.map_comp, Category.assoc]
  rfl

end Dual

section Transport

variable {A B : Type*} [Category* A] [Category* B]
  (R : A ⥤ B) (H : Aᵒᵖ ⥤ A) (L : Bᵒᵖ ⥤ B)
  (e : H ⋙ R ≅ R.op ⋙ L)

/-- A duality square on homology transports across the resolution isomorphisms. -/
theorem dual_comparison_transport
    {U V W Z : A} {U₀ V₀ W₀ Z₀ : B}
    (a : U ≅ V) (a₀ : U₀ ≅ V₀) (b : R.obj V ≅ V₀)
    (c : W ≅ Z) (c₀ : W₀ ≅ Z₀)
    (f : H.obj (Opposite.op V) ⟶ Z) (f₀ : L.obj (Opposite.op V₀) ⟶ Z₀)
    (g : R.obj Z ⟶ Z₀)
    (h : R.map f ≫ g = e.hom.app (Opposite.op V) ≫ L.map b.inv.op ≫ f₀) :
    R.map (H.map a.inv.op ≫ f ≫ c.inv) ≫ (R.map c.hom ≫ g ≫ c₀.inv) =
      e.hom.app (Opposite.op U) ≫ L.map (R.mapIso a ≪≫ b ≪≫ a₀.symm).inv.op ≫
        L.map a₀.inv.op ≫ f₀ ≫ c₀.inv := by
  let d := R.mapIso a ≪≫ b ≪≫ a₀.symm
  have hcomp : a₀.inv ≫ d.inv = b.inv ≫ R.map a.inv := by
    change a₀.inv ≫ (a₀.hom ≫ b.inv) ≫ R.map a.inv = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hleft : e.hom.app (Opposite.op U) ≫ L.map d.inv.op ≫ L.map a₀.inv.op =
      R.map (H.map a.inv.op) ≫ e.hom.app (Opposite.op V) ≫ L.map b.inv.op := by
    have hn : R.map (H.map a.inv.op) ≫ e.hom.app (Opposite.op V) =
      e.hom.app (Opposite.op U) ≫ L.map (R.map a.inv).op := e.hom.naturality a.inv.op
    rw [← L.map_comp, ← op_comp, hcomp, op_comp, L.map_comp]
    simpa only [Category.assoc] using (congrArg (· ≫ L.map b.inv.op) hn).symm
  have hright : R.map c.inv ≫ R.map c.hom ≫ g ≫ c₀.inv = g ≫ c₀.inv := by
    rw [← R.map_comp_assoc, Iso.inv_hom_id, R.map_id, Category.id_comp]
  change R.map (H.map a.inv.op ≫ f ≫ c.inv) ≫ (R.map c.hom ≫ g ≫ c₀.inv) =
    e.hom.app (Opposite.op U) ≫ L.map d.inv.op ≫ L.map a₀.inv.op ≫ f₀ ≫ c₀.inv
  simp only [R.map_comp, Category.assoc]
  rw [hright, (reassoc_of% h), ← (reassoc_of% hleft)]

end Transport

/-- Pasting the restriction, coefficient and duality squares compares the
resulting morphisms on homology. -/
theorem homology_restriction_paste {C : Type*} [Category* C]
    {A B B' C₀ C₀' D E F A' E' F' : C}
    (a : A ⟶ B) (b : B ⟶ C₀) (t : C₀ ⟶ C₀') (s : B ⟶ B') (c : C₀' ⟶ D)
    (b' : B' ⟶ C₀') (p : B' ⟶ E) (f : E ⟶ F) (d : F ⟶ D)
    (e : A ⟶ A') (r : A' ⟶ E') (u : E' ⟶ E) (q : E' ⟶ F') (v : F' ⟶ F)
    (hb : b ≫ t = s ≫ b') (hc : b' ≫ c = p ≫ f ≫ d)
    (ha : a ≫ s ≫ p = e ≫ r ≫ u) (hu : u ≫ f = q ≫ v) :
    a ≫ b ≫ t ≫ c = e ≫ r ≫ q ≫ v ≫ d := by
  rw [← Category.assoc b t c, hb, Category.assoc, hc]
  rw [← Category.assoc s p, ← Category.assoc a, ha]
  simp only [Category.assoc]
  rw [← Category.assoc u f d, hu, Category.assoc]

/-- A composite pairing given by the induction and duality comparisons commutes
with restriction when its three constituent morphisms commute with restriction. -/
theorem induced_pairing_transport {A B : Type*} [Category* A] [Category* B]
    (R : A ⥤ B) {X Z Y D : A} {X₀ Z₀ Y₀ D₀ : B}
    (b : R.obj X ≅ X₀) (e : R.obj Z ⟶ Z₀) (g : R.obj Y ⟶ Y₀) (t : R.obj D ⟶ D₀)
    (q : X ⟶ Z) (f : Z ⟶ Y) (d : D ≅ Y)
    (q₀ : X₀ ⟶ Z₀) (f₀ : Z₀ ⟶ Y₀) (d₀ : D₀ ≅ Y₀)
    (hq : R.map q ≫ e = b.hom ≫ q₀)
    (hf : R.map f ≫ g = e ≫ f₀)
    (hd : R.map d.hom ≫ g = t ≫ d₀.hom) :
    b.inv ≫ R.map (q ≫ f ≫ d.inv) ≫ t = q₀ ≫ f₀ ≫ d₀.inv := by
  have hi : R.map d.inv ≫ t = g ≫ d₀.inv := by
    apply (cancel_epi (R.mapIso d).hom).mp
    change R.map d.hom ≫ R.map d.inv ≫ t = R.map d.hom ≫ g ≫ d₀.inv
    rw [← R.map_comp_assoc, Iso.hom_inv_id, R.map_id, Category.id_comp, (reassoc_of% hd),
      Iso.hom_inv_id, Category.comp_id]
  simp only [Functor.map_comp, Category.assoc, hi, (reassoc_of% hf), (reassoc_of% hq),
    Iso.inv_hom_id_assoc]

/-- Transporting a pairing by an isomorphism and then pulling it back along
the transported morphism gives the same pairing after restriction. -/
theorem restricted_pairing_pullback_iso {A B : Type*} [Category* A] [Category* B]
    (R : A ⥤ B) (H : Aᵒᵖ ⥤ A) (L : Bᵒᵖ ⥤ B) (e : H ⋙ R ≅ R.op ⋙ L)
    {X Y : A} {U : B} (j : X ≅ Y) (f : X ⟶ H.obj (Opposite.op X)) (m : U ⟶ R.obj X) :
    (m ≫ R.map j.hom) ≫ R.map (j.inv ≫ f ≫ H.map j.inv.op) ≫
        e.hom.app (Opposite.op Y) ≫ L.map (m ≫ R.map j.hom).op =
      m ≫ R.map f ≫ e.hom.app (Opposite.op X) ≫ L.map m.op := by
  have h₁ : R.map j.hom ≫ R.map j.inv = 𝟙 (R.obj X) := by
    rw [← R.map_comp, j.hom_inv_id, R.map_id]
  have h₂ : L.map (R.map j.inv).op ≫ L.map (R.map j.hom).op = 𝟙 _ := by
    rw [← L.map_comp, ← op_comp, h₁, op_id, L.map_id]
  have hn : R.map (H.map j.inv.op) ≫ e.hom.app (Opposite.op Y) =
      e.hom.app (Opposite.op X) ≫ L.map (R.map j.inv).op :=
    e.hom.naturality j.inv.op
  simp only [op_comp, Functor.map_comp, Category.assoc]
  rw [(reassoc_of% h₁), (reassoc_of% hn), (reassoc_of% h₂)]

end ClassicalFPP.HomologyComparison
