import AlgebraicFPP.UnitaryPositiveReversal
import AlgebraicFPP.UnitarySingularReversal
import ClassicalFPP.SectionFourActualUnitaryPredicateTransport

/-! The parallelogram assertion of Theorem 3.1 from the standard unitary realization. -/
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
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {X : Representations.{0} P}

/-- Reversal at a parallelogram preserves the representation
precisely when all split exponents of that block are positive. -/
theorem reversed_iso_iff_positive (std : C.IsStandard) (hd : d.IsValid)
    (k : Fin d.length) (hk : (d.block k).IsParallelogram) :
    Nonempty (F.representation d ≅ F.representation (d.reversed k)) ↔
      ∀ i, 0 < (d.block k).exponent i := by
  refine ⟨?_,reversed_iso_of_positive std hd k hk⟩
  rintro ⟨e⟩
  apply positive_of_reversed_lowest std hd k hk
  exact (F.isLowestOnModule_pairIso_iff e _).mpr
    (std.2.2 _ (unitaryDatum_reversed_isValid d k hd)).1

/-- The orientation is immaterial precisely off the singular
hyperplanes. This is the parallelogram assertion of Theorem 3.1. -/
theorem reversed_iso_iff_nonzero (std : C.IsStandard) (hd : d.IsValid)
    (k : Fin d.length) (hk : (d.block k).IsParallelogram) :
    Nonempty (F.representation d ≅ F.representation (d.reversed k)) ↔
      ∀ i, (d.block k).exponent i ≠ 0 := by
  rw [reversed_iso_iff_positive std hd k hk]
  exact forall_congr' fun i ↦ (lt_iff_le_and_ne.trans
    (and_iff_right ((hd.1 k).2.2.2 i))).trans ne_comm

/-- The other orientation supplies a lowest compact type of the
given module precisely when its module is isomorphic to the given one. -/
theorem reversed_iso_iff_lowest (std : C.IsStandard) (hd : d.IsValid)
    (k : Fin d.length) (hk : (d.block k).IsParallelogram) :
    Nonempty (F.representation d ≅ F.representation (d.reversed k)) ↔
      F.IsLowest d (d.reversed k).lowestWeight := by
  constructor
  · rintro ⟨e⟩
    exact (F.isLowestOnModule_pairIso_iff e _).mpr
      (std.2.2 _ (unitaryDatum_reversed_isValid d k hd)).1
  exact fun hl ↦ reversed_iso_of_positive std hd k hk (positive_of_reversed_lowest std hd k hk hl)

end UnitaryMatrixCoordinates

end ClassicalFPP
