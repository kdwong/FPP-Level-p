import ClassicalFPP.SectionFourContentLevelUnitaryRealization

/-! The unitary hypotheses for an actual signed content level of the split pair. -/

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
variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "m" => p + q
local notation "t" => c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inl
local notation "P" => originalGradedLeviPair m t
local notation "Γ" => originalGradedLeviPairConjugation m t


/-- Unitary induction and the compact pictures for a signed content level. -/
def ContentLevelSeries : Prop :=
  ∃ (F : UnitarySignatureContext P p q) (hγ : F.conjugation = Γ),
    let C := contentLocalNativeUnitaryMatrixCoordinates c a ha F hγ
    C.IsStandard

theorem ContentLevelSeries.unitary (h : ContentLevelSeries c a ha) :
    ContentLevelUnitaryTheorems c a ha := by
  obtain ⟨F,hγ,std⟩ := h
  exact ⟨⟨F,hγ,std⟩⟩

end ClassicalFPP.SectionFour
