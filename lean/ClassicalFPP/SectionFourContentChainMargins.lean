import ClassicalFPP.SectionFourContentChainDirectionalRows

/-! Both ambient directions are available on a component whose original
absolute contents exceed one. -/

noncomputable section
open scoped Classical
set_option quotPrecheck false
set_option autoImplicit false

namespace ClassicalFPP.SectionFour

private theorem integral_gap {n : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (k : Fin n) (hg : 1 < signedContent μ k.castSucc - signedContent μ k.succ) :
    μ k.succ < μ k.castSucc := by
  have h := adjacent_content_bound μ hμ k
  have hr : (μ k.succ : ℝ) < μ k.castSucc := by linarith
  exact_mod_cast hr

variable {n : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
local notation "c" => signedContent μ
local notation "s" => contentChainGrading c ∘ c
include hμ

/-- A negative content below minus one makes the raised direction
ambient-dominant whenever its chosen-factor weight is dominant. -/
theorem unitary_plus_outer_rows_of_chain_margin (a : ℝ) (ha : 0 < a)
    (i : Fin (contentLevelIndexSet s a).card) (j : Fin (contentLevelIndexSet s (-a)).card)
    (hmargin : c (contentNegativeLevelIndex s a j) < -1)
    (hlocal : ((contentLocalTwistedWeight s a μ).shift .plus i j).IsDominantIntegral) :
    IsFoldedRowDominant μ (unfoldedDirectionalWeight μ .plus
      (contentLevelIndex s a i) (contentNegativeLevelIndex s a j)) := by
  let t := contentLevelIndex s a i
  let b := contentNegativeLevelIndex s a j
  have ht : s t = a := contentLevelIndex_level s a i
  have hb : s b = -a := contentNegativeLevelIndex_level s a j
  have hdom : (contentLocalTwistedWeight s a (raisedPair μ t b)).IsDominantIntegral := by
    rw [show raisedPair μ t b = unfoldedDirectionalWeight μ .plus t b from rfl,
      contentLocalTwistedWeight_directional s a ha]
    exact hlocal
  have hlevels := (contentLocal_weight_antitone_on_levels s a ha _ hdom).2
  apply unitary_plus_outer_rows_of_content_chain μ hμ a ha i j _ hlocal
  intro x hx
  have hbpos : 0 < b.val := by change x.val < b.val at hx; omega
  let k : Fin n := ⟨b.val - 1, by have := b.isLt; omega⟩
  have hk : k.succ = b := Fin.ext (by dsimp [k]; omega)
  have hxb : x ≤ k.castSucc := by change x.val ≤ k.val; dsimp [k]; omega
  have hstrict : μ b < μ k.castSucc := by
    by_cases hsame : s k.castSucc = -a
    · have hbt : b ≠ t := by intro he; rw [he, ht] at hb; linarith
      have hkt : k.castSucc ≠ t := by intro he; rw [he, ht] at hsame; linarith
      have hkb : k.castSucc ≠ b := by rw [← hk]; exact ne_of_lt Fin.castSucc_lt_succ
      have he : raisedPair μ t b b ≤ raisedPair μ t b k.castSucc :=
        hlevels hsame hb (hk ▸ Fin.castSucc_le_succ k)
      simp only [raisedPair, if_neg hbt, if_neg hkt, if_neg hkb, ite_true, add_zero] at he
      omega
    · have hg : 1 < c k.castSucc - c b := by
        by_cases hn : c k.castSucc < 0
        · have hnegative : contentChainGrading c (c k.castSucc) < 0 := by
            have hp := contentChainGrading_abs_pos c k.castSucc hn.ne
            rw [abs_of_neg hn, contentChainGrading_odd] at hp
            linarith
          apply contentChainGrading_negative_boundary c k.castSucc b
            (signedContent_antitone μ hμ (hk ▸ Fin.castSucc_le_succ k))
            hnegative
          intro he
          exact hsame (he.symm.trans hb)
        · linarith [le_of_not_gt hn]
      exact hk ▸ integral_gap μ hμ k (by simpa only [hk] using hg)
  exact hstrict.trans_le (hμ hxb)

/-- A positive content above one gives the dual ambient dominance. -/
theorem unitary_minus_outer_rows_of_chain_margin (a : ℝ) (ha : 0 < a)
    (i : Fin (contentLevelIndexSet s a).card) (j : Fin (contentLevelIndexSet s (-a)).card)
    (hmargin : 1 < c (contentLevelIndex s a i))
    (hlocal : ((contentLocalTwistedWeight s a μ).shift .minus i j).IsDominantIntegral) :
    IsFoldedRowDominant μ (unfoldedDirectionalWeight μ .minus
      (contentLevelIndex s a i) (contentNegativeLevelIndex s a j)) := by
  let t := contentLevelIndex s a i
  let b := contentNegativeLevelIndex s a j
  have ht : s t = a := contentLevelIndex_level s a i
  have hb : s b = -a := contentNegativeLevelIndex_level s a j
  have hdom : (contentLocalTwistedWeight s a (loweredPair μ t b)).IsDominantIntegral := by
    rw [show loweredPair μ t b = unfoldedDirectionalWeight μ .minus t b from rfl,
      contentLocalTwistedWeight_directional s a ha]
    exact hlocal
  have hlevels := (contentLocal_weight_antitone_on_levels s a ha _ hdom).1
  apply unitary_minus_outer_rows_of_content_chain μ hμ a ha i j _ hlocal
  intro x hx
  let k : Fin n := ⟨t.val, by change t.val < x.val at hx; have := x.isLt; omega⟩
  have hk : k.castSucc = t := Fin.ext rfl
  have htx : k.succ ≤ x := by change t.val + 1 ≤ x.val; exact Nat.succ_le_iff.mpr hx
  have hstrict : μ k.succ < μ t := by
    by_cases hsame : s k.succ = a
    · have htb : t ≠ b := by intro he; rw [he, hb] at ht; linarith
      have hkb : k.succ ≠ b := by intro he; rw [he, hb] at hsame; linarith
      have hkt : k.succ ≠ t := by rw [← hk]; exact ne_of_gt Fin.castSucc_lt_succ
      have he : loweredPair μ t b k.succ ≤ loweredPair μ t b t :=
        hlevels ht hsame (hk ▸ Fin.castSucc_le_succ k)
      simp only [loweredPair, if_neg htb, if_neg hkt, if_neg hkb, ite_true, sub_zero] at he
      omega
    · have hg : 1 < c t - c k.succ := by
        by_cases hp : 0 < c k.succ
        · apply contentChainGrading_positive_boundary c t k.succ
            (signedContent_antitone μ hμ (hk ▸ Fin.castSucc_le_succ k))
            ((contentChainGrading_pos_iff c k.succ).mpr hp)
          intro he
          exact hsame (he.symm.trans ht)
        · linarith [le_of_not_gt hp]
      exact hk ▸ integral_gap μ hμ k (by simpa only [hk] using hg)
  exact (hμ htx).trans_lt hstrict

end ClassicalFPP.SectionFour
