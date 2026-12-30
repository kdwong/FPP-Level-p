import AlgebraicFPP.Symplectic.SignatureClassification
import AlgebraicFPP.Symplectic.SplitSignedSeries
import AlgebraicFPP.Symplectic.UnitaryChangedStandard
import AlgebraicFPP.Symplectic.UnitaryRealCoordinates
import AlgebraicFPP.Symplectic.UnitaryReferenceContext

/-! A prescribed-lowest-type parametrization in one realization of
$U(p,q)$ applies to every positive signed level with that signature. -/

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

theorem signed_series_of_classification {p q : ℕ} (U : UnitaryClassification p q)
    (a : ℝ) (ha : 0 < a) :
    SignedSeries p q a ha := by
  let γ := originalGradedLeviPairConjugation (p + q) (compactFactorSignedLevel p q a)
  let K := originalNativeUnitaryCompactCoordinates p q a ha
  let G := UnitarySignatureContext.reference K γ
  let D := originalNativeUnitaryMatrixCoordinates p q a ha G rfl
  let F := U.family.onCover (U.coordinates.matrixCover D) (PairCharacter.trivialOn _)
  have hγ : F.conjugation = γ := rfl
  have he : originalNativeUnitaryMatrixCoordinates p q a ha F hγ = U.coordinates.changed D :=
    UnitaryMatrixCoordinates.equal_of_compact_lie rfl rfl
  refine ⟨F,hγ,?_⟩
  dsimp only
  rw [he]
  exact U.coordinates.changed_standard D U.standard

/-- A single family of standard unitary realizations supplies the
unitary input for every nonempty positive signed level. -/
theorem split_unitary_of_realizations (hu : UnitaryRealizations)
    (n : ℕ) (f : Fin n → ℝ) (a : ℝ) (ha : 0 < a) (hx : ∃ i, |f i| = a) :
    ContentLevelUnitaryTheorems f a ha := by
  apply ContentLevelSeries.unitary
  refine signed_series_for_level ?_ f a ha hx
  intro p q hp _ b hb
  obtain ⟨U⟩ := hu.at_signature p q hp
  exact signed_series_of_classification U b hb

end ClassicalFPP.SectionFour
