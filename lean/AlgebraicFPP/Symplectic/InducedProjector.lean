import SharedGK.Modules.Basic

/-! Transport of a split summand and its projector through a functor and an isomorphism. -/
noncomputable section
open CategoryTheory
set_option autoImplicit false

namespace ClassicalFPP.SectionFive.QuaternionicRay

universe u v u' v'

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  (F : C ⥤ D) {A B : C} {V : D} (e : V ≅ F.obj A)
  (i : B ⟶ A) (p : A ⟶ B)

theorem induced_split (h : i ≫ p = 𝟙 B) :
    (F.map i ≫ e.inv) ≫ (e.hom ≫ F.map p) = 𝟙 (F.obj B) := by
  rw [Category.assoc, e.inv_hom_id_assoc, ← F.map_comp, h, F.map_id]

theorem induced_projector {A₀ : C} (a : A ≅ A₀) (k : B ⟶ A₀) (q : A₀ ⟶ B) :
    (e.hom ≫ F.map (a.hom ≫ q)) ≫ (F.map (k ≫ a.inv) ≫ e.inv) =
      e.hom ≫ F.map (a.hom ≫ q ≫ k ≫ a.inv) ≫ e.inv := by
  simp only [Category.assoc, F.map_comp]

end ClassicalFPP.SectionFive.QuaternionicRay
