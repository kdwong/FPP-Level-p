import SharedGK.Modules.Basic
import Mathlib.CategoryTheory.NatIso

/-! The image of a morphism under two coherent comparison isomorphisms. -/

noncomputable section
open CategoryTheory
namespace ClassicalFPP.ABPTV

variable {C₀ C₁ C₂ D₀ D₁ D₂ : Type*}
  [Category C₀] [Category C₁] [Category C₂] [Category D₀] [Category D₁] [Category D₂]
  {E : D₀ ⥤ D₁} {F : C₀ ⥤ C₁} {H : D₂ ⥤ D₁} {B : C₂ ⥤ C₁}
  {L : C₀ ⥤ D₀} {K : C₁ ⥤ D₁} {A : C₂ ⥤ D₂}

set_option backward.isDefEq.respectTransparency false in
/-- A commutative comparison square also commutes after changing the
source and target of the horizontal arrow. -/
theorem bottomLayerSquare
    (α : L ⋙ E ≅ F ⋙ K) (β : A ⋙ H ≅ B ⋙ K)
    {M M' : C₀} {U : C₁} {Z Z' : C₂} {X : D₀} (μ : L.obj M' ≅ X)
    (e : F.obj M' ⟶ B.obj Z) (g : E.obj X ⟶ H.obj (A.obj Z))
    (hg : E.map μ.inv ≫ α.hom.app M' ≫ K.map e = g ≫ β.hom.app Z)
    (c : U ⟶ F.obj M) (i : M ⟶ M') (d : Z ⟶ Z') :
    K.map (c ≫ F.map i ≫ e ≫ B.map d) ≫ β.inv.app Z' =
      (K.map c ≫ α.inv.app M) ≫ E.map (L.map i ≫ μ.hom) ≫ g ≫ H.map (A.map d) := by
  have he : K.map e ≫ β.inv.app Z = α.inv.app M' ≫ E.map μ.hom ≫ g := by
    have hZ : β.inv.app Z ≫ β.hom.app Z = 𝟙 (K.obj (B.obj Z)) := β.inv_hom_id_app Z
    have hM : α.inv.app M' ≫ α.hom.app M' = 𝟙 (K.obj (F.obj M')) := α.inv_hom_id_app M'
    apply (cancel_mono (β.hom.app Z)).mp
    rw [Category.assoc, hZ, Category.comp_id,
      Category.assoc, Category.assoc, ← hg, ← Category.assoc (E.map μ.hom),
      ← E.map_comp, Iso.hom_inv_id, E.map_id, Category.id_comp,
      ← Category.assoc, hM, Category.id_comp]
  have hi : K.map (F.map i) ≫ α.inv.app M' = α.inv.app M ≫ E.map (L.map i) :=
    α.inv.naturality i
  have hd : K.map (B.map d) ≫ β.inv.app Z' = β.inv.app Z ≫ H.map (A.map d) :=
    β.inv.naturality d
  rw [K.map_comp, K.map_comp, K.map_comp, E.map_comp, Category.assoc,
    Category.assoc, Category.assoc, hd, ← Category.assoc (K.map e), he,
    ← Category.assoc (K.map (F.map i)), ← Category.assoc (K.map (F.map i)), hi]
  simp only [Category.assoc]

end ClassicalFPP.ABPTV
