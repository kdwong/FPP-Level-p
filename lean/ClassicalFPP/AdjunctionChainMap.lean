import SharedGK.Modules.Basic
import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Adjunction.Basic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits

namespace ClassicalFPP

variable {C D : Type*} [Category* C] [Category* D]
  [HasZeroMorphisms C] [HasZeroMorphisms D]
  {F : C ⥤ D} {G : D ⥤ C}
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  (adj : F ⊣ G) (J : ChainComplex C ℕ) (K : ChainComplex D ℕ)
  (ψ : J ⟶ (G.mapHomologicalComplex (ComplexShape.down ℕ)).obj K)

/-- The degreewise adjoint of a chain map is a chain map. -/
def adjointChainMap : (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj J ⟶ K where
  f n := (adj.homEquiv _ _).symm (ψ.f n)
  comm' i j _ := by
    apply (adj.homEquiv _ _).injective
    change adj.homEquiv _ _ ((adj.homEquiv _ _).symm (ψ.f i) ≫ K.d i j) =
      adj.homEquiv _ _ (F.map (J.d i j) ≫ (adj.homEquiv _ _).symm (ψ.f j))
    rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_left]
    simpa only [Equiv.apply_symm_apply, Functor.mapHomologicalComplex_obj_d,
      Functor.mapHomologicalComplex_obj_X] using ψ.comm i j

/-- A comparison augmented over the adjunction unit becomes a lift of
the identity on the induced coefficient object. -/
theorem adjointChainMap_augmentation {Z : C}
    (p : J.X 0 ⟶ Z) (q : K.X 0 ⟶ F.obj Z)
    (hψ : ψ.f 0 ≫ G.map q = p ≫ adj.unit.app Z) :
    (adjointChainMap adj J K ψ).f 0 ≫ q = F.map p := by
  change (adj.homEquiv _ _).symm (ψ.f 0) ≫ q = _
  rw [← adj.homEquiv_naturality_right_symm, hψ,
    adj.homEquiv_naturality_left_symm, adj.homEquiv_symm_unit, Category.comp_id]

end ClassicalFPP

