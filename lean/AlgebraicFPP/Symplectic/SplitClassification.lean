import AlgebraicFPP.Symplectic.SplitFamily
import AlgebraicFPP.Symplectic.UnitaryClassificationRules

/-! The split symplectic family with the unitary hypotheses stated before
the Pieri and conjugate form arguments. -/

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

def ContentLevelClassificationRules {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a) : Prop :=
  ∃ U : ContentLevelUnitaryClassification c a ha,
    (contentLocalNativeUnitaryMatrixCoordinates c a ha U.unitary U.conjugation_eq).ClassificationRules

theorem ContentLevelClassificationRules.unitaryTheorems {n : ℕ} {c : Fin n → ℝ} {a : ℝ}
    {ha : 0 < a} (h : ContentLevelClassificationRules c a ha) :
    ContentLevelUnitaryTheorems c a ha := by
  exact h.elim fun U _ ↦ ⟨U⟩

/-- The split symplectic argument with no additional compact Pieri or
contragredient sign comparison among its unitary hypotheses. -/
theorem firstLevel_split_of_classification
    (hRelScalar : RelativeLowestScalarStatement)
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    {m : ℕ}
    (J : PositiveCartan (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (m + 1)) ℝ))
    (hSRV : OrdinaryInduction.SRV.SymplecticClassificationStatements)
    (hU : ∀ (f : Fin (m + 1) → ℝ) (a : ℝ) (ha : 0 < a),
      (∃ i, |f i| = a) → ContentLevelClassificationRules f a ha)
    (hord : OrdinaryCorrespondenceStatement HasSplitParameter scalarDiscreteParameter)
    (hirr : ABPTV.GoodRangeSimple (P := originalSymplecticCartanPair (m + 1))
      (originalCompact_isLinearlyReductive (m + 1))) :
    ABPTV.FirstLevelAssertion (originalCompact_isLinearlyReductive (m + 1))
      (originalNativeCompactWeightData (m + 1)) J :=
  firstLevel_split hRelScalar hIntegrals hSplitImage J hSRV
    (fun f a ha e ↦ (hU f a ha e).unitaryTheorems) hord hirr

end ClassicalFPP.SectionFour
