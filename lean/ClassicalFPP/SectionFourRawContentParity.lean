import ClassicalFPP.SectionFourRawContentDatum
import ClassicalFPP.SectionFourRawInwardRows

/-! The small positive contents of balanced raw unitary blocks. -/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

namespace ClassicalFPP.SectionFour

private theorem rawContentDatum_integral_orientation {n : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ) (a : ℝ) (ha : 0 < a)
    (d : UnitaryBlockDatum (contentLevelIndexSet (signedContent μ) a).card
      (contentLevelIndexSet (signedContent μ) (-a)).card)
    (hd : d.IsValid)
    (hlocal : contentLocalTwistedWeight (signedContent μ) a μ = d.lowestWeight)
    (k : Fin d.length) (hbalanced : (d.block k).topSize = (d.block k).bottomSize) :
    ∃ m : ℤ, a + 1 / 2 + (d.block k).orientationOffset = m := by
  have hlen := rawContentDatum_length_eq_one μ hμ a ha d hd hlocal k
  have hu (u : Fin d.length) : u = k := by apply Fin.ext; have := u.isLt; have := k.isLt; omega
  have hlt (u v : Fin d.length) : ¬ u < v := by rw [hu u, hu v]; exact lt_irrefl _
  have hr (u : Fin d.length) : d.rhoRadical u = 0 := by
    simp [UnitaryBlockDatum.rhoRadical, hlt]
  have hn (b : Bool) (u : Fin d.length) : d.noncompactShift b u = 0 := by
    simp [UnitaryBlockDatum.noncompactShift, hlt]
  have hf₁ : (Finset.univ.filter fun i ↦ d.topBlock i = k) = Finset.univ :=
    Finset.filter_eq_self.mpr fun _ _ ↦ hu _
  have hf₂ : (Finset.univ.filter fun i ↦ d.bottomBlock i = k) = Finset.univ :=
    Finset.filter_eq_self.mpr fun _ _ ↦ hu _
  have hp : (contentLevelIndexSet (signedContent μ) a).card = (d.block k).topSize := by
    simpa [hf₁] using hd.2.2.1 k
  have hq : (contentLevelIndexSet (signedContent μ) (-a)).card = (d.block k).bottomSize := by
    simpa [hf₂] using hd.2.2.2.1 k
  have hpq := hp.trans (hbalanced.trans hq.symm)
  have hpos : 0 < (contentLevelIndexSet (signedContent μ) a).card := by
    have hs := (hd.1 k).1
    omega
  let i : Fin (contentLevelIndexSet (signedContent μ) a).card := ⟨0, hpos⟩
  obtain ⟨z, hz⟩ := hd.2.2.2.2.2.2.2.2.1 i
  have hw : d.lowestWeight.top i = (d.block k).content + (d.block k).orientationOffset := by
    simp only [UnitaryBlockDatum.lowestWeight, hr, hn, sub_zero, add_zero]
    rw [hu (d.topBlock i)]
  have hc := rawContentDatum_content μ hμ a ha d hd hlocal k
  have hδ : contentLevelDelta (signedContent μ) a =
      (contentLevelIndexSet (signedContent μ) a).card + 1 / 2 +
        contentAboveCount (signedContent μ) a + contentBelowCount (signedContent μ) (-a) := by
    unfold contentLevelDelta
    rw [← hpq]
    ring
  refine ⟨z - (contentLevelIndexSet (signedContent μ) a).card -
    contentAboveCount (signedContent μ) a - contentBelowCount (signedContent μ) (-a), ?_⟩
  push_cast
  rw [hw, hc, hδ] at hz
  linarith

/-- A balanced raw block of positive content at most one is either the
half-content rectangle or the unit-content parallelogram. -/
theorem rawContentDatum_small_balanced_shape {n : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ) (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1)
    (d : UnitaryBlockDatum (contentLevelIndexSet (signedContent μ) a).card
      (contentLevelIndexSet (signedContent μ) (-a)).card)
    (hd : d.IsValid)
    (hlocal : contentLocalTwistedWeight (signedContent μ) a μ = d.lowestWeight)
    (k : Fin d.length) (hbalanced : (d.block k).topSize = (d.block k).bottomSize) :
    (a = 1 / 2 ∧ (d.block k).shape = .rectangle) ∨
      (a = 1 ∧ (d.block k).IsParallelogram) := by
  obtain ⟨m, hm⟩ := rawContentDatum_integral_orientation μ hμ a ha d hd hlocal k hbalanced
  cases hs : (d.block k).shape with
  | rectangle =>
    simp only [UnitaryBlock.orientationOffset, hs, add_zero] at hm
    have hlo : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
    have hhi : m < (2 : ℤ) := by exact_mod_cast (show (m : ℝ) < 2 by linarith)
    have he : m = 1 := by omega
    rw [he] at hm
    exact Or.inl ⟨by norm_num at hm; linarith, rfl⟩
  | parallelogramPlus =>
    simp only [UnitaryBlock.orientationOffset, hs] at hm
    have hlo : (1 : ℤ) < m := by exact_mod_cast (show (1 : ℝ) < m by linarith)
    have hhi : m ≤ (2 : ℤ) := by exact_mod_cast (show (m : ℝ) ≤ 2 by linarith)
    have he : m = 2 := by omega
    rw [he] at hm
    exact Or.inr ⟨by norm_num at hm; linarith, Or.inl hs⟩
  | parallelogramMinus =>
    simp only [UnitaryBlock.orientationOffset, hs] at hm
    have hlo : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
    have hhi : m ≤ (1 : ℤ) := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith)
    have he : m = 1 := by omega
    rw [he] at hm
    exact Or.inr ⟨by norm_num at hm; linarith, Or.inr hs⟩
  | trapezoid =>
    have hv := (hd.1 k).2.1
    simp only [hs] at hv
    rcases hv with hv | hv <;> omega

/-- The same dichotomy follows for an actual raw block inside a
translated spectral gap, since the gap excludes an unmatched coordinate. -/
theorem rawContentDatum_small_interior_shape {n : ℕ}
    (μ : Fin n → ℤ) (hμ : Antitone μ) (a : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1)
    (d : UnitaryBlockDatum (contentLevelIndexSet (signedContent μ) a).card
      (contentLevelIndexSet (signedContent μ) (-a)).card)
    (hd : d.IsValid)
    (hlocal : contentLocalTwistedWeight (signedContent μ) a μ = d.lowestWeight)
    (k : Fin d.length) {ℓ h : ℝ} (hl : ℓ < a) (hh : a < h)
    (hgap : d.AvoidsGap (ℓ + contentLevelDelta (signedContent μ) a)
      (h + contentLevelDelta (signedContent μ) a)) :
    (a = 1 / 2 ∧ (d.block k).shape = .rectangle) ∨
      (a = 1 ∧ (d.block k).IsParallelogram) :=
  rawContentDatum_small_balanced_shape μ hμ a ha ha₁ d hd hlocal k
    (rawContentDatum_balanced_of_interior μ hμ a ha d hd hlocal k hl hh hgap)

end ClassicalFPP.SectionFour
