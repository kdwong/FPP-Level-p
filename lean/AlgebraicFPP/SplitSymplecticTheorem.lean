import AlgebraicFPP.Symplectic.SplitUniformUnitary
import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SplitFamily
import AlgebraicFPP.SplitLinearForms
import AlgebraicFPP.TheoremCartanChoice

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

open ABPTV.InvariantDifferentials
variable {G : Type} [CommRing G] [HopfAlgebra ℝ G] [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ G)]
  (H : ClassicalLinearRealGroup G)

/-- The split symplectic case of Theorem 1.1 for every connected
linear real form, under the intertwining and classification hypotheses
of the split first-level theorem. -/
theorem theorem11_split
    (hRelScalar : RelativeLowestScalarStatement)
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    {m : ℕ}
    (e : AlgebraicGroupLieAlgebra ℝ G ≃ₗ⁅ℝ⁆ LieAlgebra.Symplectic.sp (Fin (m+1)) ℝ)
    (hSRV : OrdinaryInduction.SRV.SymplecticClassificationStatements)
    (hu : UnitaryRealizations)
    (hord : OrdinaryCorrespondenceStatement HasSplitParameter scalarDiscreteParameter)
    (hirr : ABPTV.GoodRangeSimple (P := originalSymplecticCartanPair (m + 1))
      (originalCompact_isLinearlyReductive (m + 1))) :
    ABPTV.Theorem11 G H :=
  theorem11_of_cartan_choices H e fun J ↦ theorem11_of_split H e J
    (firstLevel_split hRelScalar hIntegrals hSplitImage J hSRV
      (split_unitary_of_realizations hu (m + 1)) hord hirr)

end ClassicalFPP.SectionFour
