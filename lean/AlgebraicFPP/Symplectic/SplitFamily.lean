import AlgebraicFPP.Symplectic.SplitZero
import AlgebraicFPP.Symplectic.CanonicalRange
import AlgebraicFPP.Symplectic.NativeForm
import AlgebraicFPP.Symplectic.ChamberAlignment
import AlgebraicFPP.Main
import AlgebraicFPP.ChamberParameter
import AlgebraicFPP.Symplectic.SplitLowest
import ClassicalFPP.SectionFourConclusion

/-! The first noncompact level for the split symplectic pair. -/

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

/-- The split symplectic first-level assertion. A lowest compact type,
its dominant integral row and a compatible infinitesimal parameter are
chosen in the proof. -/
theorem firstLevel_split
    (hRelScalar : RelativeLowestScalarStatement)
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    {m : ℕ}
    (J : PositiveCartan (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (m + 1)) ℝ))
    (hSRV : OrdinaryInduction.SRV.SymplecticClassificationStatements)
    (hU : ∀ (f : Fin (m + 1) → ℝ) (a : ℝ) (ha : 0 < a),
      (∃ i, |f i| = a) → ContentLevelUnitaryTheorems f a ha)
    (hord : OrdinaryCorrespondenceStatement HasSplitParameter scalarDiscreteParameter)
    (hirr : ABPTV.GoodRangeSimple (P := originalSymplecticCartanPair (m + 1))
      (originalCompact_isLinearlyReductive (m + 1))) :
    ABPTV.FirstLevelAssertion (originalCompact_isLinearlyReductive (m + 1))
      (originalNativeCompactWeightData (m + 1)) J := by
  intro X b Λ hs hb hχ hno hout
  let H := ABPTV.realInvariantForm (splitSymplecticPresentation (m + 1)) X hb
  have hH : H.Nondegenerate := hb.2.2
  have hi := (ABPTV.simple_iff_irreducible (splitSymplecticPresentation (m + 1)) X).mp hs
  obtain ⟨μ,δ,hμ,hδ,hw⟩ := split_exists_lowest_row (m := m) X hi
  obtain ⟨c⟩ := PositiveCartan.chamber_conjugacy J
    (originalLowestPositiveCartan (m + 1) μ hμ)
  exact original_sectionFourConclusion
    (hRelScalar := hRelScalar) (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) μ hμ X δ hi hδ hw hSRV hU
    hord H hH (c.parameter Λ)
    (by rw [c.character]; exact hχ) hno ((c.outside_iff Λ).mpr hout) hirr

end ClassicalFPP.SectionFour
