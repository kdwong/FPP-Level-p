import SharedGK.Modules.Basic

noncomputable section

open CategoryTheory

set_option autoImplicit false

namespace ClassicalFPP.SectionThree

universe u v
variable {C : Type u} [Category.{v} C] {U V X Y : C}

/-- The identification of the two ambient inducing modules restricts to
a unique identification of the selected direct summands, provided the
two inclusions factor through one another after transport. -/
theorem selected_summand_equiv (i : U ⟶ X) (p : X ⟶ U) (j : V ⟶ Y) (q : Y ⟶ V)
    (hip : i ≫ p = 𝟙 U) (hjq : j ≫ q = 𝟙 V) (e : X ≅ Y)
    (hij : (i ≫ e.hom) ≫ q ≫ j = i ≫ e.hom)
    (hji : (j ≫ e.inv) ≫ p ≫ i = j ≫ e.inv) :
    ∃! f : U ≅ V, f.hom ≫ j = i ≫ e.hom := by
  let f := (i ≫ e.hom) ≫ q
  let g := (j ≫ e.inv) ≫ p
  have hf : f ≫ j = i ≫ e.hom := (Category.assoc _ _ _).trans hij
  have hg : g ≫ i = j ≫ e.inv := (Category.assoc _ _ _).trans hji
  have hfg : f ≫ g = 𝟙 U := by
    rw [show g = (j ≫ e.inv) ≫ p from rfl, ← Category.assoc, ← Category.assoc,
      hf]
    simp only [Category.assoc, e.hom_inv_id_assoc, hip]
  have hgf : g ≫ f = 𝟙 V := by
    rw [show f = (i ≫ e.hom) ≫ q from rfl, ← Category.assoc, ← Category.assoc,
      hg]
    simp only [Category.assoc, e.inv_hom_id_assoc, hjq]
  refine ⟨⟨f,g,hfg,hgf⟩,hf,?_⟩
  intro a ha
  apply Iso.ext
  change a.hom = f
  simpa only [Category.assoc, hjq, Category.comp_id] using
    congrArg (fun t ↦ t ≫ q) (ha.trans hf.symm)

end ClassicalFPP.SectionThree
