import SharedGK.Modules.Basic
import ClassicalFPP.RightDerivedCoherence

/-! Coherence of natural comparison morphisms on right derived functors. -/

noncomputable section
open CategoryTheory

namespace ClassicalFPP.RightDerived

section Squares

variable {C C₁ C₂ C' D D₁ D₂ D' : Type*}
  [Category C] [Abelian C] [Category C₁] [Abelian C₁] [Category C₂] [Abelian C₂]
  [Category C'] [Abelian C'] [Category D] [Abelian D] [Category D₁] [Abelian D₁]
  [Category D₂] [Abelian D₂] [Category D'] [Abelian D']
  [EnoughInjectives C] [EnoughInjectives C₁] [EnoughInjectives C₂] [EnoughInjectives C']
  {Γ : C ⥤ D} {Γ₁ : C₁ ⥤ D₁} {Γ₂ : C₂ ⥤ D₂} {Γ' : C' ⥤ D'}
  {A₁ : D ⥤ D₁} {A₂ : D ⥤ D₂} {B₁ : D₁ ⥤ D'} {B₂ : D₂ ⥤ D'}
  {F₁ : C ⥤ C₁} {F₂ : C ⥤ C₂} {G₁ : C₁ ⥤ C'} {G₂ : C₂ ⥤ C'}
  [Γ.Additive] [Γ₁.Additive] [Γ₂.Additive] [Γ'.Additive]
  [A₁.Additive] [A₂.Additive] [B₁.Additive] [B₂.Additive]
  [F₁.Additive] [F₂.Additive] [G₁.Additive] [G₂.Additive]
  [A₁.PreservesHomology] [A₂.PreservesHomology] [B₁.PreservesHomology] [B₂.PreservesHomology]
  [F₁.PreservesHomology] [F₂.PreservesHomology] [G₁.PreservesHomology] [G₂.PreservesHomology]
  [F₁.PreservesInjectiveObjects] [F₂.PreservesInjectiveObjects]
  [G₁.PreservesInjectiveObjects] [G₂.PreservesInjectiveObjects]
  (p₁ : Γ ⋙ A₁ ≅ F₁ ⋙ Γ₁) (p₂ : Γ ⋙ A₂ ≅ F₂ ⋙ Γ₂)
  (q₁ : Γ₁ ⋙ B₁ ≅ G₁ ⋙ Γ') (q₂ : Γ₂ ⋙ B₂ ≅ G₂ ⋙ Γ')
  (e : A₁ ⋙ B₁ ⟶ A₂ ⋙ B₂) (k : F₁ ⋙ G₁ ⟶ F₂ ⋙ G₂)


set_option backward.isDefEq.respectTransparency false in
/-- For a commutative square of ordinary comparison maps, the right derived
square commutes independently of the chosen injective resolutions. -/
theorem projectionIso_square
    (h : ∀ X, e.app (Γ.obj X) ≫ B₂.map (p₂.hom.app X) ≫ q₂.hom.app (F₂.obj X) =
      B₁.map (p₁.hom.app X) ≫ q₁.hom.app (F₁.obj X) ≫ Γ'.map (k.app X))
    (X : C) (n : ℕ) :
    B₁.map ((projectionIso Γ A₁ F₁ p₁ n).hom.app X) ≫
      (projectionIso Γ₁ B₁ G₁ q₁ n).hom.app (F₁.obj X) ≫
      (Γ'.rightDerived n).map (k.app X) =
    e.app ((Γ.rightDerived n).obj X) ≫
      B₂.map ((projectionIso Γ A₂ F₂ p₂ n).hom.app X) ≫
      (projectionIso Γ₂ B₂ G₂ q₂ n).hom.app (F₂.obj X) := by
  let I := InjectiveResolution.of X
  rw [projectionIso_hom_app_eq p₁ I, projectionIso_hom_app_eq p₂ I,
    projectionIso_hom_app_eq q₁ (mapInjectiveResolution F₁ I),
    projectionIso_hom_app_eq q₂ (mapInjectiveResolution F₂ I), ← Category.assoc]
  apply projectionIsoObj_square p₁ p₂ q₁ q₂ e k _ I
  intro Y
  simpa using h Y

end Squares
end ClassicalFPP.RightDerived
