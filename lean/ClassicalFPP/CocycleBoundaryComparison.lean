import ClassicalFPP.HomCocycleComposition

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CochainComplex.HomComplex

namespace ClassicalFPP

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : CochainComplex C ℤ} {n m : ℤ}

/-- Cocycles whose difference is an actual Hom coboundary have the same
ordinary cohomology class. -/
theorem cohomologyClass_eq_of_boundary (z t : Cocycle K L m)
    (β : Cochain K L n) (h : n + 1 = m)
    (hβ : δ n m β = z.1 - t.1) :
    CohomologyClass.mk z = CohomologyClass.mk t := by
  apply sub_eq_zero.mp
  rw [← CohomologyClass.mk_sub, CohomologyClass.mk_eq_zero_iff]
  exact (mem_coboundaries_iff (z - t) n h).mpr ⟨β, hβ⟩

/-- A prescribed Hom coboundary identifies the corresponding actual
shifted morphisms in any chosen derived category. -/
theorem shiftedHom_map_eq_of_boundary [HasDerivedCategory.{w} C]
    (z t : Cocycle K L m) (β : Cochain K L n) (h : n + 1 = m)
    (hβ : δ n m β = z.1 - t.1) :
    ShiftedHom.map (Cocycle.equivHomShift.symm z) DerivedCategory.Q =
      ShiftedHom.map (Cocycle.equivHomShift.symm t) DerivedCategory.Q := by
  have hc := cohomologyClass_eq_of_boundary z t β h hβ
  have hh := congrArg CohomologyClass.toHom hc
  have hq := DerivedCategory.Q_map_eq_of_homotopy C
    (HomotopyCategory.homotopyOfEq _ _ hh)
  exact congrArg (fun f ↦ f ≫
    (DerivedCategory.Q.commShiftIso m).hom.app L) hq

end ClassicalFPP
