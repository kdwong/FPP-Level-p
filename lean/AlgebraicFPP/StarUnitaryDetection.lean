import AlgebraicFPP.StarSignature
import AlgebraicFPP.StarPacketSeries
import AlgebraicFPP.GoodRangeComparison

/-! First-level detection from good-range induction and unitary lowest-type selection. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionEight

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {n : ℕ} [Nontrivial (Fin n)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)) (C : StarCoordinates D n)
  (J : PositiveCartan (ℂ ⊗[ℝ] g))
local notation "E" => ambientPresentation P ha

/-- Section 8 for a compact Cartan of type D. The inducing series,
including the covering Levi and the occurrence of the requisite compact
types, have been eliminated from the hypotheses. -/
theorem star_firstLevel_of_unitary_selection
    (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z * z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal) (T : CompactTorusMap D C.axes 2)
    (hD : D.HasKillingNorm)
    (hgood : ∀ {B : Type} [CommRing B] [HopfAlgebra ℂ B]
      (Q : ProperThetaStableParabolic P B) (hb : IsLinearlyReductive.{0} B),
      letI := (E)
      letI := restrictedPresentation Q hb
      SectionThree.GoodRangeInductionIrreducibilityStatement Q)
    (sel : letI := (E); C.UnitaryPacketSelection) :
    FirstLevelAssertion ha D J :=
  star_firstLevel ha C J K hK T hD (goodRangeSimple_of_sectionThree ha hgood)
    (starSeries_of_unitary_selection ha C J K hK hP hD sel)

end ClassicalFPP.ABPTV
