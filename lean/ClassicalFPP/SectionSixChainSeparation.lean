import AlgebraicFPP.UnitaryChainSigns
import ClassicalFPP.SectionSixPermittedDirections
import ClassicalFPP.SectionFourTranslatedSpectralSeparation

/-! The chain estimates in the ordinary and terminal cases of Section 6. -/

noncomputable section
open scoped Classical TensorProduct
open ClassicalFPP.UnitaryBlockDatum
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ClassicalFPP.SectionSix

variable {p q : ℕ} {d : UnitaryBlockDatum p q} {s : ℝ}

/-- Every centre is at most an actual spectral coordinate of its block. -/
theorem upper_coordinate (hd : d.IsValid) (k : Fin d.length) :
    ∃ x ∈ d.spectrum, (d.block k).content ≤ x := by
  by_cases ne : (d.block k).topSize ≠ (d.block k).bottomSize
  · exact ⟨_, ⟨k, .inr ⟨ne, rfl⟩⟩, le_rfl⟩
  let i : Fin (min (d.block k).topSize (d.block k).bottomSize) :=
    ⟨0, by have := (hd.1 k).1; omega⟩
  exact ⟨_, ⟨k, .inl ⟨i, .inl rfl⟩⟩, le_add_of_nonneg_right ((hd.1 k).2.2.2 i)⟩

namespace LowerBoundary
universe u
variable {A g : Type u} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {H : (F.representation d).InvariantHermitianForm F.conjugation}
  (W : LowerBoundary d s)

/-- If the ambient form has no first-level signs, every negative
direction on this chain would have to lower a blocked row. -/
def OnlyBlocked (F : UnitarySignatureContext P p q)
    (H : (F.representation d).InvariantHermitianForm F.conjugation) : Prop :=
  ∀ ε i j, F.DirectionalWitness d H ε i j →
    W.blocked (if ε = .plus then false else true)
      (if ε = .plus then d.bottomBlock j else d.topBlock i)

variable {W} (L : F.ChainSigns) (hd : d.IsValid) (chain : d.IsFundamental)
  (norm : F.Normalized d H) (excl : W.OnlyBlocked F H)

include excl in
theorem OnlyBlocked.at_ends {a b : Fin d.length} {r : Bool}
    (h : F.AtEnds d H a b r) : W.blocked (!r) a := by
  obtain ⟨i, j, dir, _, wit⟩ := h
  have hm := excl _ _ _ wit
  cases r
  · exact (show d.topBlock i = a from dir.1) ▸
      (show W.blocked true (d.topBlock i) from hm)
  exact (show d.bottomBlock j = a from dir.2) ▸
    (show W.blocked false (d.bottomBlock j) from hm)

include L hd norm excl in
theorem no_interior {ℓ h : ℝ} (gap : d.AvoidsGap ℓ h)
    (room : ∀ r k, W.blocked r k → (d.block k).shape = .rectangle →
      (d.block k).content + 1 / 2 < h)
    {k : Fin d.length} (lo : ℓ < (d.block k).content)
    (hi : (d.block k).content < h) : False := by
  obtain ⟨t, r, lt, th, fits, free, ok⟩ := W.interior hd gap room lo hi
  exact ok (excl.at_ends (L.balanced hd norm fits free (d.interior_exponents hd gap lt th)))

include L hd norm excl chain in
theorem no_crossing {ℓ h : ℝ} (gap : d.AvoidsGap ℓ h)
    (low : ∀ k, (d.block k).content ≤ ℓ) (k : Fin d.length)
    (hit : d.Reaches k h) : False := by
  obtain ⟨r, lower, ok⟩ := W.lower hd (paired_of_reaches hit)
  obtain ⟨a, b, ka, ab, ha, flat, free, stop⟩ :=
    d.exterior_interval hd hit (d.strictBelow_of_lower hd r lower)
  exact ok a ka (excl.at_ends (L.crossing hd chain norm gap low ab ha
    (d.flat_tail ka flat) free stop))

include L hd norm excl chain in
/-- On a fundamental positive chain, either all centres and all signed
coordinates are high, or all centres and all absolute coordinates are low.
The common determinant translation s is retained throughout. -/
theorem ordinary {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (width : ℓ + 1 < h)
    (pos : ∀ k, s < (d.block k).content)
    (avoid : ∀ x ∈ d.spectrum, |x - s| ≤ ℓ ∨ h ≤ |x - s|) :
    ((∀ k, (d.block k).content ≤ s + ℓ) ∧ ∀ x ∈ d.spectrum, |x - s| ≤ ℓ) ∨
    ((∀ k, s + h ≤ (d.block k).content) ∧ ∀ x ∈ d.spectrum, h ≤ x - s) := by
  have gap : d.AvoidsGap (s + ℓ) (s + h) := by
    refine ⟨by linarith, fun x hx ↦ ?_⟩
    rcases avoid x hx with hl | hu
    · left; linarith [(abs_le.mp hl).2]
    rcases le_abs.mp hu with ht | ht
    · right; linarith
    · left; linarith
  rcases d.center_cases hd chain gap.1 with ⟨k, lo, hi⟩ | low | high
  · exfalso
    exact no_interior L hd norm excl gap
      (fun r j hj rect ↦ by linarith [W.rectangle r j hj rect]) lo hi
  · left
    refine ⟨low, ?_⟩
    rintro _ ⟨k, ⟨i, rfl | rfl⟩ | ⟨_, rfl⟩⟩
    · have hx := (gap.2 _ ⟨k, Or.inl ⟨i, Or.inl rfl⟩⟩).resolve_right
        (fun he ↦ no_crossing L hd chain norm excl gap low k ⟨i, he⟩)
      exact abs_le.mpr ⟨by linarith [pos k, (hd.1 k).2.2.2 i], by linarith⟩
    · have hx := (gap.2 _ ⟨k, Or.inl ⟨i, Or.inl rfl⟩⟩).resolve_right
        (fun he ↦ no_crossing L hd chain norm excl gap low k ⟨i, he⟩)
      exact abs_le.mpr ⟨by linarith [pos k], by linarith [(hd.1 k).2.2.2 i]⟩
    exact abs_le.mpr ⟨by linarith [pos k], by linarith [low k]⟩
  right
  have none (r k) : ¬ W.blocked r k := fun hk ↦ by linarith [high k, W.small r k hk]
  let k : Fin d.length := ⟨0, chain.1⟩
  obtain ⟨x, hx, hcx⟩ := upper_coordinate hd k
  refine ⟨high, ?_⟩
  exact (SectionFour.unitary_translated_spectral_separation F L.fundamental d H hd chain
    norm.1 norm.2.1 norm.2.2 (fun ε i j h ↦ none _ _ (excl ε i j h))
    hℓ (by linarith : 1 < h - ℓ) avoid ⟨x, hx, sub_pos.mpr ((pos k).trans_le hcx)⟩).resolve_right
      fun lo ↦ by linarith [high k, (abs_le.mp (lo x hx)).2]

include L hd norm excl in
/-- At a short terminal violation a centre one half is impossible.
A blocked rectangle cannot occur on the mixed-parity lattice. -/
theorem terminal_half {m : ℝ} (hm : 1 / 2 < m)
    (avoid : ∀ x ∈ d.spectrum, m ≤ |x - s|)
    (mixed : ∀ r k, W.blocked r k → (d.block k).shape ≠ .rectangle)
    (k : Fin d.length) : (d.block k).content - s ≠ 1 / 2 := by
  intro eq
  have gap : d.AvoidsGap (s - m) (s + m) := by
    refine ⟨by linarith, fun x hx ↦ ?_⟩
    rcases le_abs.mp (avoid x hx) with ht | ht
    · right; linarith
    · left; linarith
  exact no_interior L hd norm excl gap
    (fun r j hj rect ↦ (mixed r j hj rect).elim) (k := k) (by linarith) (by linarith)

end LowerBoundary
end ClassicalFPP.SectionSix
