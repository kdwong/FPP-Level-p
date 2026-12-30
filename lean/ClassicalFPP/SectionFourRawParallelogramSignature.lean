import ClassicalFPP.SectionFourRawContentDatum
import ClassicalFPP.SectionFourRawInwardRows
import ClassicalFPP.SectionFourRectangleWitnessChoice
import ClassicalFPP.SectionFourContentTransformNoWitness
import ClassicalFPP.SectionFourSmallContentGap

/-! The isolated inward signature witness satisfies the original row inequalities. -/

noncomputable section
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ClassicalFPP.SectionFour

/-- Lowering two distinct integral coordinates preserves dominance if
each changed coordinate is strictly above every following coordinate. -/
theorem loweredPair_antitone_of_strict {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (i j : Fin n) (hij : i ≠ j)
    (hi : ∀ x, i < x → μ x < μ i) (hj : ∀ x, j < x → μ x < μ j) :
    Antitone (loweredPair μ i j) := by
  intro a b hab
  by_cases he : a = b
  · subst b; exact le_rfl
  have hab' : a < b := lt_of_le_of_ne hab he
  have hm := hμ hab
  have hi' : a = i → μ b < μ a := by intro h; subst a; exact hi b hab'
  have hj' : a = j → μ b < μ a := by intro h; subst a; exact hj b hab'
  simp only [loweredPair]
  split_ifs <;> subst_vars <;> omega

universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation]

/-- A positive isolated parallelogram centred in a forbidden spectral
interval contradicts the absence of ambient-dominant directional witnesses.
The equality of content functions permits application after a reversal
without identifying any new representation from its numerical invariants. -/
theorem rawParallelogram_plus_interior_impossible {n : ℕ}
    (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (c : Fin (n + 1) → ℝ)
    (hc : c = signedContent μ) (a : ℝ) (ha : 0 < a)
    (U : UnitarySignatureContext P (contentLevelIndexSet c a).card
      (contentLevelIndexSet c (-a)).card)
    (h32 : U.ParallelogramInwardStatement)
    (d : UnitaryBlockDatum (contentLevelIndexSet c a).card
      (contentLevelIndexSet c (-a)).card) (hd : d.IsValid) (k : Fin d.length)
    (hshape : (d.block k).shape = .parallelogramPlus)
    (hlocal : contentLocalTwistedWeight c a μ = d.lowestWeight)
    (B : (U.representation d).InvariantHermitianForm U.conjugation)
    (hB : B.toForm.Nondegenerate) (hlow : U.IsLowest d d.lowestWeight)
    (hpos : U.PositiveOn d B d.lowestWeight)
    (hno : UnitaryNoWitnessOnOuterRows U d B μ
      (contentLevelIndex c a) (contentNegativeLevelIndex c a))
    {ℓ h : ℝ} (hl : ℓ < a) (hh : a < h)
    (hgap : d.AvoidsGap (ℓ + contentLevelDelta c a) (h + contentLevelDelta c a)) : False := by
  subst c
  have hlen := rawContentDatum_length_eq_one μ hμ a ha d hd hlocal k
  have hcontent := rawContentDatum_content μ hμ a ha d hd hlocal k
  have hexp : ∀ t, 1 / 2 < (d.block k).exponent t := by
    intro t
    apply interior_paired_exponent_gt_half hgap.1
      (by linarith : ℓ + contentLevelDelta (signedContent μ) a < (d.block k).content)
      (by linarith : (d.block k).content < h + contentLevelDelta (signedContent μ) a)
      ((hd.1 k).2.2.2 t)
    · exact hgap.2 _ ⟨k, Or.inl ⟨t, Or.inl rfl⟩⟩
    · exact hgap.2 _ ⟨k, Or.inl ⟨t, Or.inr rfl⟩⟩
  obtain ⟨i, j, _, _, hw⟩ := h32 d k B hd hlen hshape hB hlow hpos (Or.inl hexp)
  have hs := unitaryWeight_directionalStrict_of_shift_dominant d.lowestWeight .minus i j hw.1.choose
  obtain ⟨hi, hj⟩ := rawParallelogram_plus_inward_rows μ hμ a ha d hd hlen k hshape hlocal i j hs
  have hij : contentLevelIndex (signedContent μ) a i ≠
      contentNegativeLevelIndex (signedContent μ) a j := by
    intro he
    have ht := contentLevelIndex_level (signedContent μ) a i
    have hb := contentNegativeLevelIndex_level (signedContent μ) a j
    rw [he] at ht
    linarith
  have hdom := loweredPair_antitone_of_strict μ hμ _ _ hij hi hj
  exact hno .minus i j ⟨hdom.antitoneOn _, hdom.antitoneOn _⟩ hw

end ClassicalFPP.SectionFour
