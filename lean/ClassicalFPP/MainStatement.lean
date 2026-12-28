import AlgebraicFPP.Main

noncomputable section
open LieAlgebra
open scoped TensorProduct
namespace ClassicalFPP

/-- The first-level statement for the connected linear form of a classical Lie algebra. -/
abbrev FirstLevelIndefinitenessStatement {A : Type} [CommRing A] [HopfAlgebra ℝ A]
    [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ A)]
    [IsKilling ℂ (ℂ ⊗[ℝ] AlgebraicGroupLieAlgebra ℝ A)] (G : ClassicalLinearRealGroup A) : Prop :=
  ABPTV.Theorem11 A G

end ClassicalFPP
