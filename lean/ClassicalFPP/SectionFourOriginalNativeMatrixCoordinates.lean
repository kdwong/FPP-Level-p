import ClassicalFPP.SectionFourOriginalNativeMatrixGeometry
import ClassicalFPP.SectionFourNativeCompactPointConjugation
import ClassicalFPP.SectionFourOriginalContentLocalHighest
import ClassicalFPP.SectionFourContentLeviProductForm
import ClassicalFPP.SectionFourOriginalNativeProductFactor

/-! Constructed native unitary matrix coordinates on the actual original factor. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance realKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance complexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

/-- The native matrix coordinates use the actual compact entries,
the full defining Lie equivalence, and the original real involution. -/
def originalNativeUnitaryMatrixCoordinates (p q : ℕ) (a : ℝ) (ha : 0 < a)
    (F : UnitarySignatureContext
      (originalGradedLeviPair (p + q) (compactFactorSignedLevel p q a)) p q)
    (hγ : F.conjugation =
      originalGradedLeviPairConjugation (p + q) (compactFactorSignedLevel p q a)) :
    UnitaryMatrixCoordinates F where
  compact := originalNativeUnitaryCompactCoordinates p q a ha
  lie := originalNativePositiveLieEquiv p q a ha
  inclusion D := by
    exact originalNativePositiveLieEquiv_inclusion p q a ha D
  adjoint k Y := by
    exact originalNativePositiveLieEquiv_adjoint p q a ha k Y
  compactConjugation k := by
    rw [hγ]
    exact originalNativeUnitaryCompactCoordinates_conjugation p q a ha k
  lieConjugation Y := by
    rw [hγ]
    exact originalNativePositiveLieEquiv_conjugation p q a ha Y

/-- Literal grading equality transports the proved complete coordinate
structure; no matrix-equivariance identities are assumed. -/
def originalGradingNativeUnitaryMatrixCoordinates (p q : ℕ) (t : Fin (p + q) → ℝ)
    (a : ℝ) (ha : 0 < a) (ht : t = compactFactorSignedLevel p q a)
    (F : UnitarySignatureContext (originalGradedLeviPair (p + q) t) p q)
    (hγ : F.conjugation = originalGradedLeviPairConjugation (p + q) t) :
    UnitaryMatrixCoordinates F := by
  subst t
  exact originalNativeUnitaryMatrixCoordinates p q a ha F hγ

theorem originalGradingNativeUnitaryMatrixCoordinates_lie
    (p q : ℕ) (t : Fin (p + q) → ℝ) (a : ℝ) (ha : 0 < a)
    (ht : t = compactFactorSignedLevel p q a)
    (F : UnitarySignatureContext (originalGradedLeviPair (p + q) t) p q)
    (hγ : F.conjugation = originalGradedLeviPairConjugation (p + q) t) :
    (originalGradingNativeUnitaryMatrixCoordinates p q t a ha ht F hγ).lie =
      originalGradingNativeLieEquiv p q t a ha ht := by
  subst t
  rfl

theorem originalGradingNativeUnitaryMatrixCoordinates_compact
    (p q : ℕ) (t : Fin (p + q) → ℝ) (a : ℝ) (ha : 0 < a)
    (ht : t = compactFactorSignedLevel p q a)
    (F : UnitarySignatureContext (originalGradedLeviPair (p + q) t) p q)
    (hγ : F.conjugation = originalGradedLeviPairConjugation (p + q) t) :
    (originalGradingNativeUnitaryMatrixCoordinates p q t a ha ht F hγ).compact =
      originalGradingNativeUnitaryCompactCoordinates p q t a ha ht := by
  subst t
  rfl

variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "t" => c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inl

/-- The complete native unitary matrix coordinates on the actual selected
original signed-level factor in its actual prescribed axis order. -/
def contentLocalNativeUnitaryMatrixCoordinates
    (F : UnitarySignatureContext (originalGradedLeviPair (p + q) (t)) p q)
    (hγ : F.conjugation = originalGradedLeviPairConjugation (p + q) (t)) :
    UnitaryMatrixCoordinates F :=
  originalGradingNativeUnitaryMatrixCoordinates p q (t) a ha
    (contentLocalProductAxes_factor_grading c a ha) F hγ

theorem contentLocalNativeUnitaryMatrixCoordinates_lie
    (F : UnitarySignatureContext (originalGradedLeviPair (p + q) (t)) p q)
    (hγ : F.conjugation = originalGradedLeviPairConjugation (p + q) (t)) :
    (contentLocalNativeUnitaryMatrixCoordinates c a ha F hγ).lie =
      contentLocalNativeFactorLieEquiv c a ha :=
  originalGradingNativeUnitaryMatrixCoordinates_lie p q (t) a ha
    (contentLocalProductAxes_factor_grading c a ha) F hγ

theorem contentLocalNativeUnitaryMatrixCoordinates_compact
    (F : UnitarySignatureContext (originalGradedLeviPair (p + q) (t)) p q)
    (hγ : F.conjugation = originalGradedLeviPairConjugation (p + q) (t)) :
    (contentLocalNativeUnitaryMatrixCoordinates c a ha F hγ).compact =
      contentLocalNativeUnitaryCompactCoordinates c a ha :=
  originalGradingNativeUnitaryMatrixCoordinates_compact p q (t) a ha
    (contentLocalProductAxes_factor_grading c a ha) F hγ

end ClassicalFPP.SectionFour
