import ClassicalFPP.HomCocycleComposition
import ClassicalFPP.ResolutionCochainSigns

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CochainComplex.HomComplex

namespace ClassicalFPP

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
  {K F G : CochainComplex C ℤ} {n m : ℤ}

/-- The standard cone lift followed by the last triangle morphism is the
negative first cocycle, as an actual shifted morphism. -/
theorem mappingCone_liftCocycle_comp_triangle (φ : F ⟶ G)
    (α : Cocycle K F m) (β : Cochain K G n) (h : n + 1 = m)
    (he : δ n m β + α.1.comp (Cochain.ofHom φ) (add_zero m) = 0) :
    ShiftedHom.comp (Cocycle.equivHomShift.symm
      (CochainComplex.mappingCone.liftCocycle φ α β h he))
        (CochainComplex.mappingCone.triangle φ).mor₃ (by omega) =
      Cocycle.equivHomShift.symm (-α) := by
  apply Cocycle.equivHomShift.injective
  apply Cocycle.ext
  erw [equivHomShift_comp_cochain, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact mappingCone_liftCocycle_comp_negative_fst φ α β h he

/-- The actual cone lift projects to its prescribed quotient cocycle. -/
theorem mappingCone_liftCocycle_postcomp_desc (S : ShortComplex (CochainComplex C ℤ))
    (α : Cocycle K S.X₁ m) (β : Cochain K S.X₂ n) (h : n + 1 = m)
    (he : δ n m β + α.1.comp (Cochain.ofHom S.f) (add_zero m) = 0)
    (z : Cocycle K S.X₃ n)
    (hz : β.comp (Cochain.ofHom S.g) (add_zero n) = z.1) :
    (CochainComplex.mappingCone.liftCocycle S.f α β h he).postcomp
      (CochainComplex.mappingCone.descShortComplex S) = z := by
  have hl : (CochainComplex.mappingCone.inl S.f).comp
      (Cochain.ofHom (CochainComplex.mappingCone.descShortComplex S)) (add_zero (-1)) = 0 := by
    ext p q hpq
    simp only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
      CochainComplex.mappingCone.inl_v_descShortComplex_f, Cochain.zero_v]
  apply Cocycle.ext
  simp only [Cocycle.postcomp_coe, CochainComplex.mappingCone.liftCocycle_coe,
    CochainComplex.mappingCone.liftCochain, Cochain.add_comp,
    Cochain.comp_assoc_of_third_is_zero_cochain, hl, Cochain.comp_zero, zero_add,
    ← Cochain.ofHom_comp, CochainComplex.mappingCone.inr_descShortComplex, hz]

end ClassicalFPP
