import ClassicalFPP.SectionSixSecondMultiplicity

/-! The retained coordinates of Lemma 6.3 in all four parities. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionSix

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b} (hα : Antitone α)
  (hβ : Antitone β) (hε : ε ≤ 1) (hδ : δ ≤ 1)
  (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
  (ν : Exponents (smallRow β (zeroLength α) ε δ) δ)

private theorem sum_of_rows {ε δ : ℕ} (he : ε ≤ 1) (hd : δ ≤ 1)
    (v j z p l t : ℕ) (hp : p + v * z = l + (j + v) * z) :
    (2 * (v + j) + δ) * z + (l + l + t) =
      ((v + (δ - ε)) * z + (p + t) + (p + v * z)) + ε * δ * z := by
  have h : δ - ε + ε * δ = δ := by
    rcases show ε = 0 ∨ ε = 1 by omega with rfl | rfl <;> simp
    omega
  rw [add_mul] at hp
  have h' : p = l + j * z := by omega
  have hz := congrArg (· * z) h
  rw [add_mul] at hz
  rw [h', add_mul (v : ℕ) (δ - ε), add_mul (2 * (v + j)), ← hz]
  ring

include hα hβ hε hδ in
theorem retained_contents_sum (f : ℝ → ℕ) :
    let R := retainedDatum hβ hdim ν
    (∑ i, f (R.contents i)) = ∑ j, f (retainedContents α β ε δ j) := by
  intro R
  let u := zeroLength α
  let v := zeroLength β
  let s := retainedRank β u ε δ
  let hs := (retainedRank_bounds hβ hdim).2.2
  let hv := (retainedRank_bounds hβ hdim).1
  have shape : R.HasShape (smallRow β u ε δ) u ε δ := retainedDatum_shape hβ hdim ν
  have hz : zeroLength (smallRow β u ε δ) = v := zeroLength_tailWeight hβ hs hv
  have hsmall := sum_tail_contents hβ hs hv rfl f
  have hrow := shape.small_centers f
  rw [hz] at hrow
  have hplanes := hsmall.symm.trans hrow
  obtain ⟨_, _, hm, hσ, _, hf⟩ := retained_dimensions hβ hε hδ hdim ν
  change R.f = 2 * (v + R.odd.card) + δ at hf
  change R.d / 2 = u - s - (δ - ε) at hm
  change R.d % 2 = (ε - δ) + (δ - ε) at hσ
  have hleft : (∑ i, f (R.contents i)) = R.f * f 0 +
      ((∑ i, f (R.center i)) + (∑ i, f (R.center i)) +
        ∑ j : Fin (R.d / 2), f (fixedCoordinate (R.d % 2) j.val)) := by
    simp only [IntegralDatum.Index, IntegralDatum.contents, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hright : (∑ j, f (retainedContents α β ε δ j)) =
      ((∑ i : Fin u, f (rowContent α β ε δ 0 (tailIndex (SectionFive.zeroLength_le α) i))) +
       (∑ i : Fin s, f (rowContent β α δ ε 0 (tailIndex hs i)))) + ε * δ * f 0 := by
    simp only [FullIndex, Fintype.sum_sum_type, retainedContents, Function.comp_apply,
      tailCoordinates, Function.Embedding.coeFn_mk, Sum.map_inl, Sum.map_inr,
      integralContents, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    rfl
  rw [hleft, hright, hf, hm, hσ, sum_large_contents hα hβ hε hδ hdim f,
    sum_small_contents (δ := δ) hα hβ hε f]
  unfold smallRow
  rw [hsmall]
  exact sum_of_rows hε hδ _ _ _ _ _ _ hplanes

include hα hβ hε hδ in
/-- Every retained coordinate occurs exactly once. Equal plane degrees
give repeated pairs of centers, the compact string has the indicated
parity, and the real lines account for the remaining zeros. -/
theorem lemma63_coordinates :
    let R := retainedDatum hβ hdim ν
    R.HasShape (smallRow β (zeroLength α) ε δ) (zeroLength α) ε δ ∧
      ∃ e : R.Index ≃ FullIndex (zeroLength α) (retainedRank β (zeroLength α) ε δ) ε δ,
        ∀ i, retainedContents α β ε δ (e i) = R.contents i := by
  intro R
  exact ⟨retainedDatum_shape hβ hdim ν, equiv_of_equal_sums R.contents
    (retainedContents α β ε δ) (retained_contents_sum hα hβ hε hδ hdim ν)⟩

end ClassicalFPP.SectionSix
