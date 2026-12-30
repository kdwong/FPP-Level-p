import ClassicalFPP.SectionFourRectangleWitnessChoice
import ClassicalFPP.SectionFourRaisedPairStrict

/-! The sole possible obstruction to an ambient-dominant rectangular witness. -/

noncomputable section
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ClassicalFPP.SectionFour

universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation]

/-- If an interior half-content rectangle has no directional witness
satisfying the original row inequalities, an original unit-content
coordinate has absolute shifted-site multiplicity one. -/
theorem rawRectangle_interior_forces_unit_simple_site {n : ℕ}
    (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (a : ℝ) (ha : a = 1 / 2)
    (U : UnitarySignatureContext P (contentLevelIndexSet (signedContent μ) a).card
      (contentLevelIndexSet (signedContent μ) (-a)).card)
    (h31 : U.RectangularDirectionsStatement)
    (d : UnitaryBlockDatum (contentLevelIndexSet (signedContent μ) a).card
      (contentLevelIndexSet (signedContent μ) (-a)).card)
    (hd : d.IsValid) (k : Fin d.length) (hshape : (d.block k).shape = .rectangle)
    (hlocal : contentLocalTwistedWeight (signedContent μ) a μ = d.lowestWeight)
    (B : (U.representation d).InvariantHermitianForm U.conjugation)
    (hB : B.toForm.Nondegenerate) (hlow : U.IsLowest d d.lowestWeight)
    (hpos : U.PositiveOn d B d.lowestWeight)
    (hno : UnitaryNoWitnessOnOuterRows U d B μ
      (contentLevelIndex (signedContent μ) a)
      (contentNegativeLevelIndex (signedContent μ) a))
    {ℓ h : ℝ} (hl : ℓ < a) (hh : a < h)
    (hgap : d.AvoidsGap (ℓ + contentLevelDelta (signedContent μ) a)
      (h + contentLevelDelta (signedContent μ) a)) :
    ∃ x, (signedContent μ x = 1 ∨ signedContent μ x = -1) ∧
      (absoluteSites μ).count (site μ x).natAbs = 1 := by
  subst a
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  rcases rawRectangle_safe_witness_direction_or_unit_content μ hμ d hd k hshape hlocal with
    ⟨ε, hsafe⟩ | hsimple
  · have hcentre := rawContentDatum_content μ hμ (1 / 2) ha d hd hlocal k
    obtain ⟨hplus, hminus⟩ := h31 d k B
      (ℓ + contentLevelDelta (signedContent μ) (1 / 2))
      (h + contentLevelDelta (signedContent μ) (1 / 2))
      hd (rawContentDatum_length_eq_one μ hμ (1 / 2) ha d hd hlocal k)
      hshape hB hlow hpos hgap (by linarith) (by linarith)
    have hij (i : Fin (contentLevelIndexSet (signedContent μ) (1 / 2)).card)
        (j : Fin (contentLevelIndexSet (signedContent μ) (-(1 / 2))).card) :
        contentLevelIndex (signedContent μ) (1 / 2) i ≠
          contentNegativeLevelIndex (signedContent μ) (1 / 2) j := by
      intro he
      have ht := contentLevelIndex_level (signedContent μ) (1 / 2) i
      have hb := contentNegativeLevelIndex_level (signedContent μ) (1 / 2) j
      rw [he] at ht
      linarith
    cases ε with
    | plus =>
      obtain ⟨i, j, hw⟩ := hplus
      obtain ⟨hi, hj⟩ := hsafe i j hw.1.choose
      have hdom := raisedPair_antitone_of_strict μ hμ _ _ (hij i j) hi hj
      exact (hno .plus i j ⟨hdom.antitoneOn _, hdom.antitoneOn _⟩ hw).elim
    | minus =>
      obtain ⟨i, j, hw⟩ := hminus
      obtain ⟨hi, hj⟩ := hsafe i j hw.1.choose
      have hdom := loweredPair_antitone_of_strict μ hμ _ _ (hij i j) hi hj
      exact (hno .minus i j ⟨hdom.antitoneOn _, hdom.antitoneOn _⟩ hw).elim
  · exact hsimple

end ClassicalFPP.SectionFour
