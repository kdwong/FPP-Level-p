import AlgebraicFPP.OrthogonalSpectrum
import ClassicalFPP.SectionSixMatchedSpectrum

/-! An intrinsic criterion for the retained parameter of Lemma 6.3. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace ClassicalFPP.SectionSix

/-- Start with the required numbers of lines and planes. Only the
cardinality of the sign set is specified at this point. -/
theorem Exponents.nonempty {s : ℕ} {μ : Weight s} (hμ : Antitone μ) (δ : ℕ) :
    Nonempty (Exponents μ δ) := by
  have h := (residual_row_shape hμ).1
  have hle : oddLineCount μ ≤ 2 * s + δ - 2 * planeRank μ := by omega
  exact ⟨⟨fun _ ↦ 0, fun _ ↦ 0, Finset.univ.map (Fin.castLEEmb hle), by simp,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩⟩

namespace IntegralDatum

variable {J : Type*} [Fintype J] {c v : J → ℝ} {R : IntegralDatum}

theorem SplitSpectrum.symmetric (h : R.SplitSpectrum c v)
    (hc : ∀ f : ℝ → ℕ, (∑ i, f (R.contents i)) = ∑ j, f (c j)) :
    SymmetricDifferences c (fun j ↦ v j - c j) := by
  obtain ⟨e,he,hv⟩ := h.full hc
  intro F hF
  have formula (g : ℝ → ℝ → ℕ) (hg : ∀ t, g 0 t = 0) :
      (∑ j, g (c j) (v j - c j)) =
        (∑ i, g (R.center i) (R.y i)) + (∑ i, g (R.center i) (-R.y i)) +
          ∑ i : Fin (R.d / 2), g (fixedCoordinate (R.d % 2) i.val) 0 := by
    rw [← Equiv.sum_comp e (fun j ↦ g (c j) (v j - c j))]
    have hup (i) : v (e (.inr (.inl (.inl i)))) = R.center i + R.y i := hv.upper i
    have hlo (i) : v (e (.inr (.inl (.inr i)))) = R.center i - R.y i := hv.lower i
    have hfix (i) : v (e (.inr (.inr i))) = fixedCoordinate (R.d % 2) i.val := hv.fixed i
    have hsub (x y : ℝ) : x - y - x = -y := by abel
    simp only [Index, Fintype.sum_sum_type, he, contents, Sum.elim_inl, Sum.elim_inr,
      hg, hup, hlo, hfix, add_sub_cancel_left, hsub,
      sub_self, zero_sub, Finset.sum_const_zero, zero_add]
  rw [formula F hF, formula (fun x t ↦ F x (-t)) (fun t ↦ hF (-t))]
  simp only [neg_neg, neg_zero]
  rw [add_comm (∑ i, F (R.center i) (R.y i))]

theorem SplitSpectrum.fixed_zero (h : R.SplitSpectrum c v)
    (hc : ∀ f : ℝ → ℕ, (∑ i, f (R.contents i)) = ∑ j, f (c j))
    (heven : R.d % 2 = 0) (hd : 0 < R.d) : ∃ j, c j = 0 ∧ v j = 0 := by
  obtain ⟨e,he,hv⟩ := h.full hc
  let i : Fin (R.d / 2) := ⟨0, by omega⟩
  have hz : fixedCoordinate (R.d % 2) i.val = 0 := by simp [i,fixedCoordinate,heven]
  exact ⟨e (.inr (.inr i)), (he _).trans hz, (hv.fixed i).trans hz⟩

end IntegralDatum

variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}
  (hα : Antitone α) (hβ : Antitone β) (hε : ε ≤ 1) (hδ : δ ≤ 1)
  (hdim : 2 * zeroLength β + δ ≤ 2 * zeroLength α + ε)
  (v : FullIndex a b ε δ → ℝ)

local notation "c" => retainedContents α β ε δ
local notation "e" => tailCoordinates (ε := ε) (δ := δ)
  (SectionFive.zeroLength_le α) (retained_le β (zeroLength α) ε δ)
local notation "s" => retainedRank β (zeroLength α) ε δ
local notation "d" => 2 * zeroLength α + ε - (2 * (s) + δ)

include hα hε hδ in
/-- Existence of a retained parameter is equivalent to symmetry of the
nonzero content blocks and the single zero forced by a compact string of
positive even dimension. The sign assignment is independent of this
criterion. -/
theorem retained_spectrum_iff :
    (∃ ν, RetainedSpectrum α β ε δ (retainedDatum hβ hdim ν) v) ↔
    SymmetricDifferences (c) (fun j ↦ v ((e) j) - (c) j) ∧
      ((d) % 2 = 0 → 0 < (d) → ∃ j, (c) j = 0 ∧ v ((e) j) = 0) := by
  constructor
  · rintro ⟨ν,h⟩
    unfold RetainedSpectrum at h
    have hc := retained_contents_sum hα hβ hε hδ hdim ν
    exact ⟨h.symmetric hc, h.fixed_zero hc⟩
  rintro ⟨hs,hz⟩
  obtain ⟨ν⟩ := Exponents.nonempty (retained_weight_bound hβ hdim).1 δ
  obtain ⟨x,y,hx,hy,hm⟩ := (retainedDatum hβ hdim ν).exponents_of_symmetry
    (v := v ∘ (e)) (retained_contents_sum hα hβ hε hδ hdim ν) hs hz
  exact ⟨{ν with x := x, y := y, lines := hx, planes := hy},hm⟩

end ClassicalFPP.SectionSix
