import AlgebraicFPP.UnitarySelectionUnique
import AlgebraicFPP.Symplectic.ConjugateSeriesProof
import AlgebraicFPP.Symplectic.UnitaryHighestUnique
import AlgebraicFPP.Symplectic.UnitaryDualForms

/-! Duality of the prescribed unitary modules and their isotypic forms. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates
open UnitaryBlockDatum SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {X : Representations.{0} P}

/-- The dual parameter gives the conjugate module under the standard
compact and induced realizations. No assertion about the commutant of
a tempered induction is needed. -/
theorem conjugate_of_standard (std : C.IsStandard)
    (sep : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) :
    F.ConjugateParameters sep := by
  intro d hd hH
  let Y := (F.representation d).conjugateModule F.conjugation sep
  have hy : Y.IsIrreducible :=
    (Representations.conjugateModule_irreducible_iff F.conjugation sep _).mpr
      (F.irreducible d hd)
  refine selected_of_standard std (d.dual_valid hd) hy
    (C.conjugate_series sep std d hd hH) ?_
  rw [d.dual_lowest]
  exact C.conjugate_lowest sep std C.compact.highest_unique
    (F.representation d) d.lowestWeight (std.2.2 _ hd).1

/-- Transport of the signs on the compact isotypic spaces to
the dual datum follows from the standard realization alone. -/
theorem dual_forms_of_standard (std : C.IsStandard) : F.DualIsotypicForms :=
  UnitarySignatureContext.dual_forms_of_conjugate R.separates
    C std C.compact.highest_unique (conjugate_of_standard std _)

end UnitaryMatrixCoordinates

end ClassicalFPP
