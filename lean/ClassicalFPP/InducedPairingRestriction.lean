import ClassicalFPP.HomologyExactComparison

noncomputable section

open CategoryTheory Opposite

namespace ClassicalFPP.HomologyComparison

/-- Restriction of an induced pairing.  The coefficient map is compared by
naturality, and the two outside factors by their respective squares. -/
theorem induced_pairing_of_comparisons
    {C C₀ A A₀ : Type*} [Category* C] [Category* C₀] [Category* A] [Category* A₀]
    (Z : C ⥤ A) (Z₀ : C₀ ⥤ A₀) (R : A ⥤ A₀) (r : C ⥤ C₀) (e : Z ⋙ R ≅ r ⋙ Z₀)
    {X Y : C} {Y₀ : C₀} {V D : A} {V₀ D₀ T : A₀}
    (b : R.obj V ≅ V₀) (h : R.obj D ⟶ T) (m : T ⟶ D₀)
    (q : V ⟶ Z.obj X) (d : D ≅ Z.obj Y)
    (q₀ : V₀ ⟶ Z₀.obj (r.obj X)) (d₀ : D₀ ≅ Z₀.obj Y₀)
    (f : X ⟶ Y) (j : r.obj Y ⟶ Y₀)
    (hq : R.map q ≫ e.hom.app X = b.hom ≫ q₀)
    (hd : (R.map d.hom ≫ e.hom.app Y) ≫ Z₀.map j = (h ≫ m) ≫ d₀.hom) :
    b.inv ≫ R.map (q ≫ Z.map f ≫ d.inv) ≫ h ≫ m =
      q₀ ≫ Z₀.map (r.map f ≫ j) ≫ d₀.inv := by
  have hf : R.map (Z.map f) ≫ e.hom.app Y ≫ Z₀.map j = e.hom.app X ≫ Z₀.map (r.map f ≫ j) := by
    have hn : R.map (Z.map f) ≫ e.hom.app Y = e.hom.app X ≫ Z₀.map (r.map f) :=
      e.hom.naturality f
    rw [← Category.assoc, hn, Category.assoc, Z₀.map_comp]
  exact induced_pairing_transport R b (e.hom.app X) (e.hom.app Y ≫ Z₀.map j)
    (h ≫ m) q (Z.map f) d q₀ (Z₀.map (r.map f ≫ j)) d₀ hq hf
    ((Category.assoc _ _ _).symm.trans hd)

/-- A second pullback of a transported pairing is pullback by the composite. -/
theorem induced_pairing_pullback_comp
    {A : Type*} [Category* A] (H : Aᵒᵖ ⥤ A) {U V X Y : A}
    (i : U ⟶ V) (b : V ⟶ X) (g : X ⟶ Y) (e : Y ⟶ H.obj (op X))
    {g₀ : V ⟶ H.obj (op V)} (hg : b ≫ g ≫ e ≫ H.map b.op = g₀) :
    i ≫ g₀ ≫ H.map i.op = (i ≫ b) ≫ g ≫ e ≫ H.map (i ≫ b).op := by
  rw [← hg]
  simp only [op_comp, H.map_comp, Category.assoc]

end ClassicalFPP.HomologyComparison
