import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourUnitaryBlockSpectralCenters

namespace ClassicalFPP.SectionThree

open SectionFour

variable {p q : ℕ} {d : UnitaryBlockDatum p q} {ℓ h : ℝ}

/-- On a nonempty chain satisfying the conclusion of Lemma 3.3, any one
of the block contents distinguishes its two possible locations. -/
theorem high_chain_iff (hd : d.IsValid) (hlt : ℓ < h)
    (ha : (∀ x ∈ d.spectrum, h ≤ x) ∨ ∀ x ∈ d.spectrum, |x| ≤ ℓ)
    (i : Fin d.length) :
    (∀ x ∈ d.spectrum, h ≤ x) ↔ ℓ < (d.block i).content := by
  constructor
  · intro hs
    have hh := unitaryBlock_center_high d hd 0 h (by simpa using hs) i
    exact hlt.trans_le (by simpa using hh)
  · intro hi
    refine ha.resolve_right (fun hb ↦ ?_)
    have hl := unitaryBlock_center_abs_le d hd 0 ℓ (by simpa using hb) i
    rw [sub_zero] at hl
    exact hi.not_ge (abs_le.mp hl).2

/-- The paragraph following Lemma 3.3. For chains ordered by decreasing
content the union of the upper components is an initial segment. -/
theorem upper_chains_initial {ι : Type*} [Preorder ι] {r s : ι → ℕ}
    (D : ∀ i, UnitaryBlockDatum (r i) (s i))
    (hv : ∀ i, (D i).IsValid) (k : ∀ i, Fin (D i).length)
    (ho : Antitone (fun i ↦ ((D i).block (k i)).content)) (hlt : ℓ < h)
    (ha : ∀ i, (∀ x ∈ (D i).spectrum, h ≤ x) ∨ ∀ x ∈ (D i).spectrum, |x| ≤ ℓ) :
    IsLowerSet {i | ∀ x ∈ (D i).spectrum, h ≤ x} ∧
      ∀ i, (¬ ∀ x ∈ (D i).spectrum, h ≤ x) → ∀ x ∈ (D i).spectrum, |x| ≤ ℓ := by
  refine ⟨?_,fun i hi ↦ (ha i).resolve_left hi⟩
  intro i j hji hi
  exact (high_chain_iff (hv j) hlt (ha j) (k j)).mpr
    (lt_of_lt_of_le ((high_chain_iff (hv i) hlt (ha i) (k i)).mp hi) (ho hji))

end ClassicalFPP.SectionThree
