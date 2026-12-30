import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveUnitaryBoundary
import ClassicalFPP.SectionFiveQuaternionicSiegelPair
import ClassicalFPP.SectionFourTranslatedUnitaryChain
import ClassicalFPP.SectionFourTranslatedSpectralSeparation
import ClassicalFPP.SectionFourUnitaryBlockSpectralCenters
import ClassicalFPP.SectionFourCoarseSelectedSpectralGap
import ClassicalFPP.SymplecticSpectralGap

/-! The unitary chains in the proof for Sp(p,q). -/

noncomputable section
open ClassicalFPP.SectionFour
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (p q : ℕ) : (originalQuaternionicSiegelPair p q).Presentation :=
  inLieCoordinatesPresentation (SectionSix.compactUnitaryMatrixPair p q) (quaternionicSiegelMatrixCoordinates p q)

/-- A translated fundamental unitary chain in the absolute spectrum S. -/
structure UnitaryChain (S : Set ℝ) where
  p : ℕ
  q : ℕ
  U : UnitarySignatureContext (originalQuaternionicSiegelPair p q) p q
  d : UnitaryBlockDatum p q
  shift : ℝ
  B : (U.representation d).InvariantHermitianForm U.conjugation
  valid : d.IsValid
  connected : d.IsFundamental
  nondegenerate : B.toForm.Nondegenerate
  lowest : U.IsLowest d d.lowestWeight
  normalized : U.PositiveOn d B d.lowestWeight
  fundamental : U.FundamentalGapStatement
  interior : U.InteriorBoundaryStatement
  exterior : U.PrescribedExteriorBoundaryStatement
  positive : ∀ k, 0 < (d.block k).content - shift
  spectrum : ∀ y ∈ d.spectrum, |y - shift| ∈ S

namespace UnitaryChain
variable {S : Set ℝ} (T : UnitaryChain S)
  {ℓ h : ℝ} (gap : AbsoluteSpectralGap S ℓ h)

abbrev center (k : Fin T.d.length) := (T.d.block k).content - T.shift

abbrev lowered (ε : UnitaryDirection) (i : Fin T.p) (j : Fin T.q) :=
  T.center (if ε = .plus then T.d.bottomBlock j else T.d.topBlock i)

/-- Both directions are excluded whenever the lowered coordinate has
content greater than one. -/
def ExcludesLarge : Prop :=
  ∀ ε i j, 1 < T.lowered ε i j → ¬ T.U.DirectionalWitness T.d T.B ε i j

include gap in
theorem avoids : T.d.AvoidsGap (ℓ + T.shift) (h + T.shift) :=
  unitary_translated_avoidsGap_of_absolute_spectrum T.d T.shift gap.nonneg
    (by linarith [gap.width]) (fun x hx ↦ gap.separates _ (T.spectrum x hx))

include gap in
theorem center_le_of_not_reaching (k : Fin T.d.length) (hk : T.center k < h)
    (hn : ¬ T.d.Reaches k (h + T.shift)) : T.center k ≤ ℓ := by
  have ha := (T.avoids gap).2
  unfold center at *
  by_cases hp : 0 < min (T.d.block k).topSize (T.d.block k).bottomSize
  · let i := (⟨0, hp⟩ : Fin (min (T.d.block k).topSize (T.d.block k).bottomSize))
    have hl := (ha _ ⟨k, Or.inl ⟨i, Or.inl rfl⟩⟩).resolve_right (fun hu ↦ hn ⟨i, hu⟩)
    linarith [(T.valid.1 k).2.2.2 i]
  · have he : (T.d.block k).topSize ≠ (T.d.block k).bottomSize := by
      have := (T.valid.1 k).1
      omega
    rcases ha _ ⟨k, Or.inr ⟨he, rfl⟩⟩ with h' | h' <;> linarith

include gap in
/-- Lemma 3.3 away from zero and Theorem 3.2 on the chain through zero.
Small centres need only be low. Their upper endpoints may still be high. -/
theorem separation (hno : T.ExcludesLarge)
    (hsafe : ∀ k, T.center k ≤ 1 → T.center k ≤ ℓ) :
    (∀ x ∈ T.d.spectrum, h ≤ x - T.shift) ∨
      (∀ k, (T.d.block k).content ≤ ℓ + T.shift) ∧
      ∀ k, 1 < T.center k → ¬ T.d.Reaches k (h + T.shift) := by
  have hwidth : 1 < h - ℓ := by linarith [gap.width]
  by_cases hbig : ∀ k, 1 < T.center k
  · have hp : ∃ x ∈ T.d.spectrum, 0 < x - T.shift := by
      by_contra! hn
      let k : Fin T.d.length := ⟨0, T.connected.1⟩
      exact (T.positive k).not_ge (unitaryBlock_center_mem_convex T.d T.valid k T.shift
        (Set.Iic 0) (convex_Iic _) hn)
    rcases unitary_translated_spectral_separation T.U T.fundamental T.d T.B T.valid
        T.connected T.nondegenerate T.lowest T.normalized (fun ε i j ↦ hno ε i j (hbig _))
        gap.nonneg hwidth (fun x hx ↦ gap.separates _ (T.spectrum x hx)) hp with hh | hl
    · exact Or.inl hh
    · refine Or.inr ⟨fun k ↦ ?_, ?_⟩
      · linarith [(abs_le.mp (unitaryBlock_center_abs_le T.d T.valid T.shift ℓ hl k)).2]
      · rintro k _ ⟨i, hi⟩
        linarith [(abs_le.mp (hl _ ⟨k, Or.inl ⟨i, Or.inl rfl⟩⟩)).2]
  push Not at hbig
  obtain ⟨u, hu⟩ := hbig
  have hfirst (k : Fin T.d.length) (hk : k.val = 0) :
      (T.d.block k).content ≤ T.shift + 1 := by
    have hku : (T.d.block k).content ≤ (T.d.block u).content :=
      T.valid.2.1.monotone (show k ≤ u by omega)
    unfold center at hu
    linarith
  have ha := T.avoids gap
  have hl : ∀ k, (T.d.block k).content ≤ ℓ + T.shift := by
    apply unitary_translated_zero_chain_centres_le T.d T.connected gap.nonneg hwidth hfirst
    intro k
    by_contra! hk
    obtain ⟨t, ε, i, j, _, ht, _, hi, hj, _, w⟩ := T.interior T.d k T.B _ _ T.valid
      T.connected T.nondegenerate T.lowest T.normalized ha hk.1 hk.2
    apply hno ε i j _ w
    unfold lowered
    rw [hi, hj, ite_self]
    exact lt_of_not_ge (fun ht' ↦ (not_lt_of_ge (hsafe t ht')) (by unfold center; linarith))
  refine Or.inr ⟨hl, ?_⟩
  intro k hk hreach
  obtain ⟨ε, hε⟩ := paired_block_strict_direction T.d T.valid k hreach
  obtain ⟨a, b, i, j, hka, _, _, _, hdir, _, w⟩ := T.exterior T.d k ε T.B _ _
    T.valid T.connected T.nondegenerate T.lowest T.normalized ha hl hreach hε
  apply hno ε i j _ w
  have hc : T.center k ≤ T.center a := sub_le_sub_right (T.valid.2.1.monotone hka) _
  unfold lowered
  cases ε <;> simp only [UnitaryBlockDatum.IsChainDirection] at hdir
  · simpa only [if_true, hdir.2] using (show 1 < T.center a from hk.trans_le hc)
  · simpa only [reduceCtorEq, if_false, hdir.1] using (show 1 < T.center a from hk.trans_le hc)

end UnitaryChain
end ClassicalFPP.SectionFive
