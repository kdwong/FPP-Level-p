import ClassicalFPP.SectionFourCoarseFactorPositiveCartan
import ClassicalFPP.SectionFourRegularGradingParabolic

/-! The actual coarse unitary factor as a reductive Levi in its own symplectic algebra. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance realKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance complexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable {n : ℕ} (μ : Fin n → ℤ)
local notation "s" => signContentGrading (signedContent μ)
local notation "m" => (contentLevelIndexSet s 1).card + (contentLevelIndexSet s (-1)).card

def coarseContentFactorGrading : Fin m → ℝ :=
  s ∘ (contentLocalProductAxes s 1 zero_lt_one).symm ∘ Sum.inl

theorem coarseContentFactorGrading_ne_zero (hc : signedContent μ ≠ 0) :
    coarseContentFactorGrading μ ≠ 0 := by
  intro hz
  apply signContentGrading_ne_zero (signedContent μ) hc
  funext i
  have haxis (hi : |s i| = 1) : s i = 0 := by
    let j := (contentLocalFactorAxes s 1 zero_lt_one).symm ⟨i, hi⟩
    have h := congrFun hz j
    change s ((contentLocalProductAxes s 1 zero_lt_one).symm (.inl j)) = 0 at h
    rw [contentLocalProductAxes_inl] at h
    change s ((contentLocalFactorAxes s 1 zero_lt_one)
      ((contentLocalFactorAxes s 1 zero_lt_one).symm ⟨i, hi⟩)).val = 0 at h
    rwa [Equiv.apply_symm_apply] at h
  rcases signContentGrading_values (signedContent μ) i with hi | hi | hi
  · exact haxis (by rw [hi]; norm_num)
  · exact hi
  · exact haxis (by rw [hi]; norm_num)

theorem coarseContentFactorGrading_adapted (hμ : Antitone μ)
    (α : (originalNativeFullCartan m).root)
    (hα : (originalNativeFullPositiveCartan m
      (contentLocalOriginalPositiveVector s 1 zero_lt_one μ)
      (contentLocalOriginalPositiveVector_signed_injective s 1 zero_lt_one μ hμ)).rootBase.IsPos α) :
    0 ≤ (α.1 (originalNativeFullCartanParameter m (coarseContentFactorGrading μ))).re := by
  apply originalRegularGrading_sign_adapted m
    (contentLocalOriginalPositiveVector s 1 zero_lt_one μ)
    (contentLocalOriginalPositiveVector_signed_injective s 1 zero_lt_one μ hμ)
    1 zero_lt_one (coarseContentFactorGrading μ) ?_ α hα
  simpa only [one_smul, coarseContentFactorGrading] using
    (coarseContentLocalPositiveVector_sign μ).symm

/-- The selected coarse unitary Lie algebra, with the positive Cartan
inherited from the same original lowest weight, is an actual proper Levi. -/
def coarseContentFactorParabolic (hμ : Antitone μ) (hc : signedContent μ ≠ 0) :
    ProperThetaStableParabolic (originalSymplecticCartanPair m)
      (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra m (coarseContentFactorGrading μ)) :=
  originalRegularGradingParabolic m
    (contentLocalOriginalPositiveVector s 1 zero_lt_one μ)
    (contentLocalOriginalPositiveVector_signed_injective s 1 zero_lt_one μ hμ)
    (coarseContentFactorGrading μ) (coarseContentFactorGrading_ne_zero μ hc)
    (coarseContentFactorGrading_adapted μ hμ)

end ClassicalFPP.SectionFour
