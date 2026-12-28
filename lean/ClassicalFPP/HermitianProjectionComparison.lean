import ClassicalFPP.HomologyExactComparison

noncomputable section

open CategoryTheory Opposite

namespace ClassicalFPP.HomologyComparison

theorem restrict_homology_comp {A : Type*} [Category* A] (H : Aᵒᵖ ⥤ A)
    {J Y T W S V X E N : A} (p : J ⟶ Y) (g : Y ⟶ T) (z : T ⟶ W) (z₁ : T ⟶ S) (z₂ : S ⟶ W)
    (t : J ⟶ H.obj (op V)) (b₁ : V ≅ X) (b₂ : X ≅ E) (f : H.obj (op E) ⟶ N) (r : N ⟶ W)
    (hz : z = z₁ ≫ z₂)
    (h : p ≫ g ≫ z = t ≫ H.map b₁.inv.op ≫ H.map b₂.inv.op ≫ f ≫ r) :
    p ≫ g ≫ z₁ ≫ z₂ = t ≫ H.map (b₁ ≪≫ b₂).inv.op ≫ (f ≫ r) := by
  rw [← hz, h]
  simp only [Iso.trans_inv, op_comp, H.map_comp, Category.assoc]

theorem group_middle_projection {A : Type*} [Category* A]
    {U V W X Y : A} (a : U ≅ V) (b : V ≅ W) (c : W ≅ X) (d : X ≅ Y) {e : U ≅ Y}
    (h : e.hom = (a ≪≫ b ≪≫ c ≪≫ d).hom) :
    e = a ≪≫ (b ≪≫ c) ≪≫ d := by
  apply Iso.ext
  rw [h]
  simp only [Iso.trans_hom, Category.assoc]

theorem group_middle_map {A : Type*} [Category* A]
    {U V W X Y : A} (a : U ⟶ V) (b : V ⟶ W) (c : W ⟶ X) (d : X ⟶ Y) :
    (a ≫ b) ≫ c ≫ d = a ≫ (b ≫ c) ≫ d := by
  simp only [Category.assoc]

/-- To compare the two derived morphisms, it suffices to compare their
homology maps. The two appearances of the intermediate resolution then
cancel by naturality of the right derived functor. -/
theorem derivedComparison_of_homology
    {A B : Type*} [Category* A] [Category* B]
    (R : A ⥤ B) (H : Aᵒᵖ ⥤ A) (L : Bᵒᵖ ⥤ B) (e : H ⋙ R ≅ R.op ⋙ L)
    {U V W Z : A} {U₀ V₀ W₀ Z₀ Y Y' T : B}
    (a : U ≅ V) (a₀ : U₀ ≅ V₀) (b : R.obj V ≅ V₀)
    (c : W ≅ Z) (c₀ : W₀ ≅ Z₀) (c' : Y ≅ Y')
    (f : H.obj (op V) ⟶ Z) (f₀ : L.obj (op V₀) ⟶ Z₀)
    (u : R.obj Z ⟶ T) (v : T ⟶ Y') (w : Y' ⟶ Z₀)
    {d : R.obj U ≅ U₀} {t : R.obj W ⟶ Y} {q : Y ⟶ W₀}
    {p : H.obj (op U) ⟶ W} {s : L.obj (op U₀) ⟶ W₀}
    (h : R.map f ≫ u ≫ v ≫ w = e.hom.app (op V) ≫ L.map b.inv.op ≫ f₀)
    (hb : d = R.mapIso a ≪≫ b ≪≫ a₀.symm)
    (hz : t = R.map c.hom ≫ u ≫ v ≫ c'.inv)
    (hq : c'.inv ≫ q = w ≫ c₀.inv)
    (hp : p = H.map a.inv.op ≫ f ≫ c.inv)
    (hs : s = L.map a₀.inv.op ≫ f₀ ≫ c₀.inv) :
    (R.map p ≫ t) ≫ q = (e.hom.app (op U) ≫ L.map d.inv.op) ≫ s := by
  have ht : t ≫ q = R.map c.hom ≫ (u ≫ v ≫ w) ≫ c₀.inv := by
    rw [hz]
    simp only [Category.assoc, hq]
  rw [Category.assoc, Category.assoc, ht, hp, hs, hb]
  exact HomologyComparison.dual_comparison_transport R H L e a a₀ b c c₀ f f₀ (u ≫ v ≫ w) h

end ClassicalFPP.HomologyComparison
