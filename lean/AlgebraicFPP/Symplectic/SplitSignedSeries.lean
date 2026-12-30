import AlgebraicFPP.Symplectic.SplitCompactSeries

/-! Reduction to the unitary groups of positive dimension at most the
ambient symplectic rank. Only the two cardinalities of a signed level
enter the choice of its unitary realization. -/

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

def SignedSeries (p q : ℕ) (a : ℝ) (ha : 0 < a) : Prop :=
  ∃ (F : UnitarySignatureContext
        (originalGradedLeviPair (p + q) (compactFactorSignedLevel p q a)) p q)
    (hγ : F.conjugation =
      originalGradedLeviPairConjugation (p + q) (compactFactorSignedLevel p q a)),
    let C := originalNativeUnitaryMatrixCoordinates p q a ha F hγ
    C.IsStandard

theorem SignedSeries.reindex {p q : ℕ} {a : ℝ} {ha : 0 < a}
    (hs : SignedSeries p q a ha) (t : Fin (p+q) → ℝ)
    (ht : t = compactFactorSignedLevel p q a) :
    ∃ (F : UnitarySignatureContext (originalGradedLeviPair (p+q) t) p q)
      (hγ : F.conjugation = originalGradedLeviPairConjugation (p+q) t),
      let C := originalGradingNativeUnitaryMatrixCoordinates p q t a ha ht F hγ
      C.IsStandard := by
  subst t
  exact hs

theorem signed_series_for_level {n : ℕ}
    (hs : ∀ p q : ℕ, 0 < p+q → p+q ≤ n → ∀ (a : ℝ) (ha : 0 < a), SignedSeries p q a ha)
    (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a) (hx : ∃ i, |c i| = a) :
    ContentLevelSeries c a ha := by
  obtain ⟨i,hi⟩ := hx
  have hn : 0 < (contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card := by
    rcases contentLevelIndex_cover c a i hi with ⟨u,_⟩ | ⟨v,_⟩
    · have := u.isLt
      omega
    · have := v.isLt
      omega
  have hd := Fintype.card_congr (contentLocalProductAxes c a ha)
  simp only [Fintype.card_sum,Fintype.card_fin] at hd
  have he := hs _ _ hn (by omega) a ha
  exact he.reindex _ (contentLocalProductAxes_factor_grading c a ha)

end ClassicalFPP.SectionFour
