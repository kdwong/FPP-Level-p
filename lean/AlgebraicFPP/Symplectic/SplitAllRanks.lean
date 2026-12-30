import AlgebraicFPP.Symplectic.SplitZero
import AlgebraicFPP.Symplectic.SplitBySeries
import AlgebraicFPP.Symplectic.SplitUniformUnitary

/-! Theorem 1.1 for split symplectic groups in every rank. -/

noncomputable section
open Langlands.HarishChandra
open CategoryTheory Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
open scoped ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

attribute [local instance] LieRing.ofAssociativeRing

/-- The first-level assertion for the real split symplectic group.
The rank-zero assertion is unconditional. All standard-module and
classification hypotheses are confined to positive rank. -/
theorem firstLevel_split_all (n : ℕ)
    (J : PositiveCartan (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ))
    (hRelScalar : 0 < n → RelativeLowestScalarStatement)
    (hIntegrals : 0 < n → SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : 0 < n → PositiveSplitIntertwinerStatement)
    (hSRV : 0 < n → OrdinaryInduction.SRV.SymplecticClassificationStatements)
    (hU : ∀ p q : ℕ, 0 < p+q → p+q ≤ n →
      Nonempty (UnitaryClassification p q))
    (hord : 0 < n → OrdinaryCorrespondenceStatement HasSplitParameter scalarDiscreteParameter)
    (hirr : 0 < n → ABPTV.GoodRangeSimple (P := originalSymplecticCartanPair n)
      (originalCompact_isLinearlyReductive n)) :
    ABPTV.FirstLevelAssertion (originalCompact_isLinearlyReductive n)
      (originalNativeCompactWeightData n) J := by
  cases n with
  | zero => exact firstLevel_split_zero J
  | succ m =>
    have hm : 0 < m + 1 := Nat.succ_pos _
    have hs (p q : ℕ) (hp : 0 < p+q) (hle : p+q ≤ m+1) (a : ℝ) (ha : 0 < a) :
        SignedSeries p q a ha := by
      obtain ⟨U⟩ := hU p q hp hle
      exact signed_series_of_classification U a ha
    exact firstLevel_split_of_series (hRelScalar hm) (hIntegrals hm) (hSplitImage hm)
      J (hSRV hm) (signed_series_for_level hs) (hord hm) (hirr hm)

end ClassicalFPP.SectionFour
