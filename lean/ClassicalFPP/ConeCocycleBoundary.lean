import ClassicalFPP.HomCocycleComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CochainComplex.HomComplex

namespace ClassicalFPP

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
  {K : CochainComplex C ℤ} {n m : ℤ}

/-- The quotient cocycle differs from the prescribed signed cone-triangle
composition by the actual coboundary of the coefficient lift. -/
theorem mappingCone_desc_boundary
    (S : ShortComplex (CochainComplex C ℤ)) (h : n + 1 = m)
    (z : Cocycle S.X₁ K n) (β : Cochain S.X₂ K n) (x : Cocycle S.X₃ K m)
    (hz : (Cochain.ofHom S.f).comp β (zero_add n) = z.1)
    (hx : (Cochain.ofHom S.g).comp x.1 (zero_add m) = δ n m β) :
    (x.precomp (CochainComplex.mappingCone.descShortComplex S)).1 =
      δ n m (CochainComplex.mappingCone.descCochain S.f
        (0 : Cochain S.X₁ K (n - 1)) β (by omega)) +
      m.negOnePow • (Cocycle.equivHomShift (K := CochainComplex.mappingCone S.f) (n := m) (ShiftedHom.comp
        (CochainComplex.mappingCone.triangle S.f).mor₃
        (Cocycle.equivHomShift.symm z) (by omega))).1 := by
  have hp : (Cocycle.equivHomShift (K := CochainComplex.mappingCone S.f) (n := m) (ShiftedHom.comp
      (CochainComplex.mappingCone.triangle S.f).mor₃
      (Cocycle.equivHomShift.symm z) (by omega))).1 =
        (-(CochainComplex.mappingCone.fst S.f).1).comp z.1 (by omega) := by
    erw [equivHomShift_comp_cochain, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    rfl
  have hq : (x.precomp (CochainComplex.mappingCone.descShortComplex S)).1 =
      (CochainComplex.mappingCone.snd S.f).comp (δ n m β) (zero_add m) := by
    simp only [Cocycle.precomp_coe, CochainComplex.mappingCone.descShortComplex,
      CochainComplex.mappingCone.ofHom_desc, CochainComplex.mappingCone.descCochain,
      Cochain.comp_zero, zero_add, Cochain.comp_assoc_of_second_is_zero_cochain, hx]
  rw [hp, hq, CochainComplex.mappingCone.δ_descCochain _ _ _ _ m h]
  simp only [δ_zero, zero_add, hz, Cochain.comp_units_smul,
    Cochain.neg_comp, smul_neg]
  abel

end ClassicalFPP
