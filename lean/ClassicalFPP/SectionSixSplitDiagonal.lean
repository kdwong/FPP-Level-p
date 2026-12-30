import ClassicalFPP.SectionSixNormalizedBorelCharacter

/-! The split diagonal in the given Borel of the unitary Levi. -/

noncomputable section
open Matrix Module LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing
open SectionFour
universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "M" => UnitaryMatrixLie p q

open private ClassicalFPP.SectionSix.unitarySplitBasis_inverse_star from ClassicalFPP.SectionSixNormalizedBorelCharacter

private theorem unrotate_diagonal (t : Fin (p + q) → ℂ) :
    (Q.splitBasis⁻¹ : M) * ((Q.splitBasis : M) * diagonal t * (Q.splitBasis⁻¹ : M)) *
      (Q.splitBasis : M) = diagonal t := by
  have h : (Q.splitBasis⁻¹ : M) * (Q.splitBasis : M) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp Q.splitBasis.isUnit)
  rw [← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h, mul_one]

/-- All diagonal matrices in the assigned split basis belong to the
actual Borel. In particular each individual parameter can be read off
from the inducing line, without a regularity assumption. -/
def unitarySplitDiagonal (t : Fin (p + q) → ℂ) : Q.borel :=
  ⟨C.lie.symm ((Q.splitBasis : M) * diagonal t * (Q.splitBasis⁻¹ : M)), by
    rw [Q.borel_entries]
    constructor
    · rw [Q.levi_entries]
      intro i j h
      rw [C.lie.apply_symm_apply, Matrix.mul_apply, ClassicalFPP.SectionSix.unitarySplitBasis_inverse_star]
      apply Finset.sum_eq_zero
      intro l _
      rw [Matrix.mul_diagonal]
      by_cases hi : d.coordinateBlock i = (Q.order l).1
      · have hj : d.coordinateBlock j ≠ (Q.order l).1 := fun hj ↦ h (hi.trans hj.symm)
        change _ * star ((Q.splitBasis : M) j l) = 0
        rw [Q.support j l hj, star_zero, mul_zero]
      · rw [Q.support i l hi, zero_mul, zero_mul]
    · intro i j h
      have he : i ≠ j := by rintro rfl; exact lt_irrefl _ h
      rw [C.lie.apply_symm_apply, unrotate_diagonal, Matrix.diagonal_apply_ne _ he]⟩

theorem unitarySplitDiagonal_matrix (t : Fin (p + q) → ℂ) :
    unitarySplitBorelMatrix Q (unitarySplitDiagonal Q t) = diagonal t := by
  change (Q.splitBasis⁻¹ : M) * C.lie (C.lie.symm _) * (Q.splitBasis : M) = _
  rw [C.lie.apply_symm_apply, unrotate_diagonal]

/-- The diagonal matrix unit indexed by a slot of an individual block. -/
def slotElement (i : d.SplitSlot) : Q.borel :=
  unitarySplitDiagonal Q (Pi.single (Q.order.symm i) 1)

theorem slotElement_trace (i : d.SplitSlot) : (C.lie (slotElement Q i : g)).trace = 1 := by
  rw [← unitarySplitBasis_trace Q.splitBasis]
  change (unitarySplitBorelMatrix Q (slotElement Q i)).trace = _
  rw [slotElement, unitarySplitDiagonal_matrix, Matrix.trace_diagonal]
  simp [Pi.single_apply]

theorem slotElement_differential (i : d.SplitSlot) :
    unitaryNormalizedBorelDifferential Q (slotElement Q i) =
      ((d.leviContent i.1 + d.splitExponent i + d.splitRho i : ℝ) : ℂ) := by
  change unitaryInducingDifferential Q.order (unitarySplitBorelMatrix Q (slotElement Q i)) = _
  rw [slotElement, unitarySplitDiagonal_matrix]
  simp [unitaryInducingDifferential, Pi.single_apply]

end ClassicalFPP.SectionSix
