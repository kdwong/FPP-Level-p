import AlgebraicFPP.Symplectic.SiegelStandardSeries
import AlgebraicFPP.Symplectic.QuaternionicByHC

/-! Restriction of a single unitary family to every quaternionic Siegel datum. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 720000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    (L := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

/-- The conjugations arising from all choices of lowest weight are
determined by the same compact and Lie algebra coordinates. -/
theorem siegelHCSeries_of_standard {p q : ℕ} (h : SiegelStandardSeries p q) :
    SiegelHCSeries p q := by
  intro α β ha hb i
  let K := compactUnitaryFactorCoordinates p q
  let γ := quaternionicSiegelUnitaryConjugation p q α β ha hb i
  exact h.realization (compactUnitaryFactor_pointsSeparate p q) γ
    (fun X ↦ siegelMatrixCoordinates p q α β ha hb i (X.context K γ) rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

end ClassicalFPP.SectionFive
