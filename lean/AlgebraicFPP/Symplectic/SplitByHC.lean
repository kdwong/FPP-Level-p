import AlgebraicFPP.Symplectic.LowestStandardSeries
import AlgebraicFPP.Symplectic.SplitBySeries
import AlgebraicFPP.Symplectic.UnitaryHCSeries

/-! The signed content factors with canonical compact and tangent representations. -/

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
section Content
variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "m" => p + q
local notation "t" => c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inl
local notation "P" => originalGradedLeviPair m t
local notation "Γ" => originalGradedLeviPairConjugation m t


local notation "K" => contentLocalNativeUnitaryCompactCoordinates c a ha

def ContentHCSeries : Prop :=
  ∃ X : UnitaryHCSeries (P) p q,
    let F := X.context (K) (Γ)
    let C := contentLocalNativeUnitaryMatrixCoordinates c a ha F rfl
    C.LowestStandardSeries

theorem ContentHCSeries.series (h : ContentHCSeries c a ha) : ContentLevelSeries c a ha := by
  obtain ⟨X,hX⟩ := h
  let F := X.context (K) (Γ)
  let C := contentLocalNativeUnitaryMatrixCoordinates c a ha F rfl
  exact ⟨F,rfl,X.standard (K) (Γ) C
    (contentLocalNativeUnitaryMatrixCoordinates_compact c a ha F rfl) (C.realizes_of_lowest_series hX)⟩

end Content

theorem firstLevel_split_of_hc
    (hRelScalar : RelativeLowestScalarStatement)
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    {m : ℕ}
    (J : PositiveCartan (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (m + 1)) ℝ))
    (hSRV : OrdinaryInduction.SRV.SymplecticClassificationStatements)
    (hU : ∀ (f : Fin (m + 1) → ℝ) (a : ℝ) (ha : 0 < a),
      (∃ i, |f i| = a) → ContentHCSeries f a ha)
    (hord : OrdinaryCorrespondenceStatement HasSplitParameter scalarDiscreteParameter)
    (hirr : ABPTV.GoodRangeSimple («P» := originalSymplecticCartanPair (m + 1))
      (originalCompact_isLinearlyReductive (m + 1))) :
    ABPTV.FirstLevelAssertion (originalCompact_isLinearlyReductive (m + 1))
      (originalNativeCompactWeightData (m + 1)) J :=
  firstLevel_split_of_series hRelScalar hIntegrals hSplitImage J hSRV
    (fun f a ha h ↦ ContentHCSeries.series f a ha (hU f a ha h)) hord hirr

end ClassicalFPP.SectionFour
