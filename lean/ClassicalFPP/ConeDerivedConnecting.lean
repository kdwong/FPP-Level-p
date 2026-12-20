import ClassicalFPP.CocycleBoundaryComparison
import ClassicalFPP.ConeCocycleBoundary
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CochainComplex.HomComplex DerivedCategory

namespace ClassicalFPP

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A lifted Hom cochain computes the actual derived connecting morphism
for any short exact sequence of complexes and any target complex. -/
theorem mappingCone_desc_derived_connecting
    (S : ShortComplex (CochainComplex C ℤ)) (hS : S.ShortExact)
    {K : CochainComplex C ℤ} {n m : ℤ} (h : n + 1 = m)
    (z : Cocycle S.X₁ K n) (β : Cochain S.X₂ K n) (x : Cocycle S.X₃ K m)
    (hz : (Cochain.ofHom S.f).comp β (zero_add n) = z.1)
    (hx : (Cochain.ofHom S.g).comp x.1 (zero_add m) = δ n m β) :
    ShiftedHom.map (Cocycle.equivHomShift.symm x) DerivedCategory.Q =
      m.negOnePow • ShiftedHom.comp (triangleOfSESδ hS)
        (ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q) (by omega) := by
  let q := CochainComplex.mappingCone.descShortComplex S
  letI : QuasiIso q := CochainComplex.mappingCone.quasiIso_descShortComplex (S := S) hS
  let c := Cocycle.equivHomShift (K := CochainComplex.mappingCone S.f) (n := m)
    (ShiftedHom.comp (CochainComplex.mappingCone.triangle S.f).mor₃
      (Cocycle.equivHomShift.symm z) (by omega))
  let γ := CochainComplex.mappingCone.descCochain S.f
    (0 : Cochain S.X₁ K (n - 1)) β (by omega)
  have hb : δ n m γ = (x.precomp q).1 - (m.negOnePow • c).1 :=
    (eq_sub_iff_add_eq).mpr (mappingCone_desc_boundary S h z β x hz hx).symm
  have hm := shiftedHom_map_eq_of_boundary (x.precomp q) (m.negOnePow • c) γ h hb
  erw [Cocycle.equivHomShift_symm_precomp,
    ← ShiftedHom.mk₀_comp 0 rfl q, ShiftedHom.map_comp, ShiftedHom.map_mk₀,
    ShiftedHom.mk₀_comp, map_zsmul_unit] at hm
  have hm' : DerivedCategory.Q.map q ≫
      ShiftedHom.map (Cocycle.equivHomShift.symm x) DerivedCategory.Q =
      m.negOnePow •
        (ShiftedHom.map (CochainComplex.mappingCone.triangle S.f).mor₃ DerivedCategory.Q).comp
          (ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q) (by omega) := by
    simp only [Units.smul_def, ShiftedHom.map_smul, c, AddEquiv.symm_apply_apply,
      ShiftedHom.map_comp, CochainComplex.mappingCone.triangle_obj₁] at hm
    convert hm using 1
    simp only [Units.smul_def]
  apply (cancel_epi (DerivedCategory.Q.map q)).mp
  rw [hm']
  rw [Linear.comp_units_smul]
  congr 1
  simp only [ShiftedHom.comp, ← Category.assoc]
  rw [descShortComplex_triangleOfSESδ]
  rfl

end ClassicalFPP

