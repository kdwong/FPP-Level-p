import SharedGK.Modules.Basic

noncomputable section
open CategoryTheory

namespace ClassicalFPP.InductionStage

/-- A composite of two natural evaluations separated by a fixed
morphism is again natural in the target. -/
theorem composite_evaluation_natural {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {U V U' V' : D}
    (E : ∀ X, (U ⟶ F.obj X) → (U' ⟶ F.obj X))
    (T : ∀ X, (V ⟶ F.obj X) → (V' ⟶ F.obj X))
    (he : ∀ X Y (f : U ⟶ F.obj X) (q : X ⟶ Y), E Y (f ≫ F.map q) = E X f ≫ F.map q)
    (ht : ∀ X Y (f : V ⟶ F.obj X) (q : X ⟶ Y), T Y (f ≫ F.map q) = T X f ≫ F.map q)
    (b : V ⟶ U') (a : U ⟶ V')
    (X Y : C) (l : U ⟶ F.obj X) (q : X ⟶ Y) :
    a ≫ T Y (b ≫ E Y (l ≫ F.map q)) = (a ≫ T X (b ≫ E X l)) ≫ F.map q := by
  rw [he, ← Category.assoc b, ht, Category.assoc]

end ClassicalFPP.InductionStage
