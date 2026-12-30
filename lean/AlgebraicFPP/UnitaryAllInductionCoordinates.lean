import AlgebraicFPP.UnitaryInductionGeometry
import AlgebraicFPP.UnitaryBlockCoordinatesExist

/-! Existence of ordinary and cohomological induction coordinates for every valid block datum. -/
noncomputable section
open WithConv Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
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
  {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)
  {d : UnitaryBlockDatum p q}
local notation "M" => UnitaryMatrixLie p q
local notation "A₁" => (ℂ ⊗[ℝ] A)

open ABPTV

theorem has_induction_coordinates [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (K : CompactRealization A)
    (hF : F.conjugation.coordinate = CoordinateConjugation.complexification A)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid) : C.HasInductionCoordinates d := by
  letI : FiniteDimensional ℂ g :=
    FiniteDimensional.of_injective C.lie.toLinearEquiv.toLinearMap C.lie.injective
  let s := d.standardSplitBasis hd
  obtain ⟨B,D,hB,hD,hBH,hDH,⟨W⟩⟩ :=
    C.exists_block_restrictions K hF d s.matrix s.orthonormal
  letI := hB
  letI := hD
  letI := hBH
  letI := hDH
  exact ⟨B,D,hB,hD,hBH,hDH,⟨BlockRestrictions.coordinates (s := s) W⟩⟩

end UnitaryMatrixCoordinates

end ClassicalFPP
