import ClassicalFPP.OrdinaryElementCentralizer
import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryCompactSplitGrading
import AlgebraicFPP.DiagonalResolution

/-! The intersection with the second parabolic is the upper triangular Borel of the Levi in the specified split basis. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "M" => UnitaryMatrixLie p q
local notation "A₁" => (ℂ ⊗[ℝ] A)

open ABPTV BlockInductionCoordinates
namespace BlockRestrictions
variable {s : d.StandardSplitBasis} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (W : C.BlockRestrictions d s.matrix B D)
variable [FiniteDimensional ℂ g]
local notation "H" => blockElement C d
local notation "L₀" => ClassicalFPP.OrdinaryInduction.SRV.elementCentralizer (H)
local notation "U" => nonnegativeAdjointSubalgebra (H)
local notation "N" => adjointGradingRadical (H)

theorem split_diagonal :
    (splitLie C s).toLieHom (splitElement C s) =
      diagonal fun i ↦ (splitHeight s i : ℂ) :=
  splitElement_entries

theorem borel_entries (x : g) :
    x ∈ ((L₀) ⊓ nonnegativeAdjointSubalgebra (splitElement C s)) ↔
      x ∈ (L₀) ∧ ∀ i j, (s.order j).2.val < (s.order i).2.val →
        ((s.matrix⁻¹ : M) * C.lie x * (s.matrix : M)) i j = 0 := by
  change (x ∈ (L₀) ∧ x ∈ nonnegativeAdjointSubalgebra (splitElement C s)) ↔ _
  rw [MatrixResolution.nonnegative_entries (L := (splitLie C s).toLieHom)
    (splitLie C s).injective (split_diagonal (C := C) (s := s))]
  simp only [splitHeight,neg_lt_neg_iff,Nat.cast_lt]
  <;> rfl

end BlockRestrictions

end UnitaryMatrixCoordinates

end ClassicalFPP
