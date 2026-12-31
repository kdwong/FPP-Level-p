import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePositiveOrdered
import AlgebraicFPP.PlaneNaturalStages

/-! Restriction of standard integrals to split summands of the inducing coefficient. -/
noncomputable section
open CategoryTheory Representation Langlands.HarishChandra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule LieAlgebra Module
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 825000
set_option maxRecDepth 2600
set_option Elab.async false

namespace ClassicalFPP.SectionSeven
open SectionSix SectionFour SectionFive Representations OrdinaryInduction

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

namespace IntegralComparison
variable {C D : Type*} [Category C] [Category D]
    (F W : C ⥤ D) {Z V : C} (b : F.obj Z ⟶ W.obj Z)

def Commutes : Prop :=
  ∀ q : Z ⟶ Z, F.map q ≫ b = b ≫ W.map q

def restrict (i : V ⟶ Z) (p : Z ⟶ V) : F.obj V ⟶ W.obj V :=
  F.map i ≫ b ≫ W.map p

theorem natural (h : Commutes F W b) (i : V ⟶ Z) (p : Z ⟶ V) (hi : i ≫ p = 𝟙 V) :
    F.map i ≫ b = restrict F W b i p ≫ W.map i := by
  rw [restrict,Category.assoc,Category.assoc,← W.map_comp,← h,
    ← Category.assoc,← F.map_comp,← Category.assoc,hi,Category.id_comp]

theorem in_stages (h : Commutes F W b) {X Y : D} (e : X ≅ F.obj Z)
    (e' : Y ≅ W.obj Z) (f : X ⟶ Y) (hf : f = e.hom ≫ b ≫ e'.inv)
    (q : Z ⟶ Z) :
    (e.hom ≫ F.map q ≫ e.inv) ≫ f = f ≫ e'.hom ≫ W.map q ≫ e'.inv := by
  rw [hf]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rw [← Category.assoc (F.map q),h,Category.assoc]

#print axioms natural
#print axioms in_stages
end IntegralComparison
end ClassicalFPP.SectionSeven
