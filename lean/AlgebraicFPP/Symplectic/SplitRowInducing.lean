import AlgebraicFPP.Symplectic.SplitRowSigns
import AlgebraicFPP.UnitaryInducingCharacter

/-! The restored real labels give the infinitesimal character on each unitary inducing block. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
namespace ClassicalFPP.SectionFour.LevelRefinement

open RealFineSupport

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hm : Monotone F) (ho : ∀ t, F (-t) = -F t) (a : ℝ) (ha : 0 < a)
local notation "c" => signedContent μ
local notation "s" => F ∘ signedContent μ
local notation "p" => (contentLevelIndexSet s a).card
local notation "q" => (contentLevelIndexSet s (-a)).card
local notation "t" => refineLevel F a ∘ signedContent μ
local notation "η" => contentLocalTwistedWeight s a μ
local notation "t₀" => contentLevelDelta s a
local notation "π₁" => contentLevelIndex (s) a
local notation "π₂" => contentNegativeLevelIndex (s) a
local notation "v" => Sum.elim (fun i : Fin p ↦ t ((π₁) i)) (fun i : Fin q ↦ -t ((π₂) i))
local notation "ε" => fun j : Fin p ⊕ Fin q ↦ compactFactorSigns p q (finSumFinEquiv j)
local notation "σ" => signedLevelIndex (s) a ha

include hμ hm ho in
theorem inducing_of_rows (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hw : (η) = d.lowestWeight)
    (w : Fin n → ℂ) (hr : ∀ i, (w i).im = 0)
    (hlabel : d.LabelledCharacter
      (fun j ↦ (signedPair (c) (fun i ↦ (w i).re) ((σ) j)).2 + (t₀)))
    (ξ : Fin p ⊕ Fin q → ℂ)
    (hξ : ∀ j, ξ j = ((ε) j : ℂ) * (w ((σ) j) -
      (gradingSign (t ((σ) j)) : ℂ) * ((n : ℂ) + 1 - (contentLevelDelta (t) ((v) j) : ℂ)))) :
    d.InducingCharacter ((n + 1 : ℕ) : ℝ) ξ := by
  have he (j : Fin p ⊕ Fin q) :
      ξ j = (((signedPair (c) (fun i ↦ (w i).re) ((σ) j)).2 -
        ((n : ℝ) + 1 - contentLevelDelta (t) ((v) j)) : ℝ) : ℂ) := by
    have hw' : w ((σ) j) = ((w ((σ) j)).re : ℂ) := by
      apply Complex.ext <;> simp [hr]
    have hs := congrArg Complex.ofReal (row_grade μ F ho a ha j).2
    push_cast at hs
    rw [hξ,hw',mul_sub,← mul_assoc (((ε) j : ℝ) : ℂ) (gradingSign (t ((σ) j)) : ℂ),
      hs,one_mul,← signed_scalar μ F hm ho a ha]
    push_cast <;> rfl
  refine d.inducingCharacter_of_real _ ξ ?_ _ hlabel ?_
  · intro j
    rw [he,Complex.ofReal_im]
  intro E hE i
  have h := delta_relative μ hμ F hm ho a ha d hd hw (E i)
  rw [hE] at h
  rw [he,Complex.ofReal_re,Nat.cast_add,Nat.cast_one]
  linarith only [h]

end ClassicalFPP.SectionFour.LevelRefinement
