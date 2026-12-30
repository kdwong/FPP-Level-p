import AlgebraicFPP.Symplectic.CanonicalRange
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCSectionThree
import ClassicalFPP.SectionFiveUnitaryChain
import ClassicalFPP.SectionFiveGap
import ClassicalFPP.SectionFiveBlocks
import ClassicalFPP.SectionFiveQuaternionicDeformationParameters
import ClassicalFPP.SectionThreeGoodRangeRealization

/-! From the absolute gap to the simultaneous deformation of the retained lines. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra ClassicalFPP.SectionThree ClassicalFPP.SectionFour
open scoped TensorProduct Classical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 500000

namespace ClassicalFPP.SectionFive

section Segments
variable {A g ι : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] [Fintype ι]
  {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation] (X : HC.{0} ρP.pair)

/-- Induction in stages for the nonempty initial segments of positive
contents. The same signed parameter is used for every segment. -/
def SelectedSegments (c v : ι → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → (∃ i, t ≤ c i) →
    ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B)
      (Q : ProperThetaStableParabolic P B) (T : Q.ambientPair.Presentation),
      letI := T
      ∃ (Z : ABPTV.SelectedCohomologicalDatum Q X) (E : ClassicalSegmentCoordinates Q Z.parameter ι),
      (∀ i, i ∈ E.segment ↔ t ≤ c i) ∧
      ∀ i, (E.basis.repr (Z.parameter + Q.rhoU) i).re = v i

end Segments

section Canonical
variable {A g ι : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)] [Fintype ι]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {P : CartanPair A g}
  (ha : RationalComodule.IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A))
  (X : HC.{0} (ABPTV.ambient P ha))

/-- Under the hypothesis excluding weakly good induction, the shifted
coordinates cannot separate along the indicated compact segment. -/
theorem no_separated_segment
    (hX : letI := ABPTV.ambientPresentation P ha
          (ABPTV.inCoordinates (P := P.pairCoordinates) (ABPTV.ambientPresentation P ha) X).IsIrreducible)
    (hno : ¬ ABPTV.HasProperWeaklyGood ha X)
    (hgood : ABPTV.GoodRangeSimple (P := P) ha)
    {c v : ι → ℝ}
    (hseg : SelectedSegments (ρP := ABPTV.ambientPresentation P ha) X c v)
    {ℓ h : ℝ} (gap : AbsoluteSpectralGap (Set.range fun i ↦ |v i|) ℓ h)
    (hb : ∀ i, (h ≤ c i → h ≤ v i) ∧ (c i < h → |v i| ≤ ℓ)) : False := by
  obtain ⟨i, hi⟩ := gap.upper_mem
  have hh : 0 < h := by linarith [gap.nonneg, gap.width]
  have hc : h ≤ c i := le_of_not_gt fun hlt ↦ by linarith [(hb i).2 hlt, gap.width]
  obtain ⟨B, _, _, Q, T, Z, E, he, hv⟩ := hseg h hh ⟨i, hc⟩
  letI := T
  exact hno (ABPTV.realization_of_separated_induction ha Z E hX hgood hh
    (show ℓ < h by linarith [gap.width])
    (fun j hj ↦ (hv j).symm ▸ (hb j).1 ((he j).mp hj))
    (fun j hj ↦ (hv j).symm ▸ (hb j).2 (lt_of_not_ge fun ht ↦ hj ((he j).mpr ht))))

end Canonical

/-- The second coordinate of a retained pair has content (k+1)/2.
This includes the common zero tail. -/
theorem retained_content {p q : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (hab : zeroLength β ≤ zeroLength α)
    (i : Fin (retainedRank β (zeroLength α))) :
    let hs := (retainedRank_bounds hβ hab).2.2
    content (sites α β) (site β (tailIndex hs i)) = ((tailWeight β hs i : ℝ) + 1) / 2 := by
  intro hs
  let j := tailIndex hs i
  change content (sites α β) (site β j) = ((β j : ℝ) + 1) / 2
  by_cases hz : β j = 0
  · have h : q - j.val ≤ zeroLength β := by have := (zero_iff_tail hβ j).mp hz; omega
    simpa only [site, hz, Nat.cast_zero, zero_add] using
      paired_zero_content hα hβ (Nat.sub_pos_of_lt j.isLt) (h.trans hab) h
  have hj := mt (zero_iff_tail hβ j).mpr hz
  have hl : q - retainedRank β (zeroLength α) ≤ j.val := Nat.le_add_right _ _
  let hb := (retainedRank_bounds hβ hab).1
  let t : Fin (retainedRank β (zeroLength α) - zeroLength β) :=
    ⟨q - zeroLength β - (j.val + 1), by omega⟩
  have he : positiveIndex hs hb t = j := Fin.ext (by dsimp [positiveIndex, t]; omega)
  have hmem : site β j ∈ sites α β :=
    Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩))
  rw [← splitContent_eq_content hα hβ hmem, ← he, (positive_site_parameters β hs hb).1 t]
  exact (original_residual_contents hα hβ hab).1 t _ le_rfl

/-- The signed coordinates of the unitary chains, their quaternionic
pairs and the unmatched compact string. The exponents are oriented
nonnegatively as in (5.1). -/
structure QuaternionicSpectrum {ι : Type} {s : ℕ} (c v : ι → ℝ)
    (r : Fin s → ι) (E : Set ℝ) (x : Fin s → ℝ) where
  count : ℕ
  chain : Fin count → UnitaryChain (Set.range fun i ↦ |v i|)
  coordinates : ∀ i, ∃ j t, (chain j).center t = c i ∧
    v i + (chain j).shift ∈ (chain j).d.spectrum
  pairs : ∀ i, ∃ j t l, (chain j).center t = c (r i) ∧
    ((chain j).d.block t).exponent l = x i
  allocation : ∀ j t l, (chain j).center t ∈ E ∨
    ∃ i, (chain j).center t = c (r i) ∧
      ((chain j).d.block t).exponent l = x i

namespace QuaternionicSpectrum
variable {ι : Type} {s m : ℕ} {c v : ι → ℝ} {k : Fin s → ℕ} {x : Fin s → ℝ}
  {r : Fin s → ι} {E : Set ℝ} (S : QuaternionicSpectrum c v r E x)
  (hr : ∀ i, c (r i) = ((k i : ℝ) + 1) / 2) (hext : ∀ z ∈ E, 1 < z)
  {ℓ h : ℝ} (gap : AbsoluteSpectralGap (Set.range fun i ↦ |v i|) ℓ h)
  (hw : ∀ j, (S.chain j).ExcludesLarge)
/-- The sites left over after pairing occur as the unmatched coordinates
of unequal unitary blocks. -/
def MatchesUnpaired {p q : ℕ} (α : Weight p) (β : Weight q)
    (hβ : Antitone β) (hab : zeroLength β ≤ zeroLength α) : Prop :=
  let b := zeroLength β
  let h := retainedRank_bounds hβ hab
  let u := fun i : Fin (retainedRank β (zeroLength α) - b) ↦
    i.val + 1 + β (positiveIndex h.2.2 h.1 i) / 2
  ∀ t ∈ Finset.Icc 1 (zeroLength α - b) \ Finset.univ.image u, ∃ j k,
    let B := ((S.chain j).d.block k)
    B.topSize ≠ B.bottomSize ∧
    (S.chain j).center k = splitSymplecticContent (sites α β) (2 * b + 2 * t)

/-- Proposition 5.2 enumerates the unmatched sites in increasing order. -/
theorem fixed_coordinates {p q : ℕ} {α : Weight p} {β : Weight q}
    (hα : Antitone α) (hβ : Antitone β) (hab : zeroLength β ≤ zeroLength α)
    (matchSites : S.MatchesUnpaired α β hβ hab)
    (a : ℕ) (ha : 0 < a) (ha' : a ≤ zeroLength α - retainedRank β (zeroLength α)) :
    ∃ i, |v i| = a := by
  obtain ⟨e, he⟩ := (original_residual_contents hα hβ hab).2
  let i : Fin (zeroLength α - retainedRank β (zeroLength α)) := ⟨a - 1, by omega⟩
  obtain ⟨j, k, hne, hc⟩ := matchSites _ (e i).property
  have hz := (S.chain j).spectrum _ ⟨k, Or.inr ⟨hne, rfl⟩⟩
  change |(S.chain j).center k| ∈ Set.range _ at hz
  rw [hc, he i, abs_of_nonneg (by positivity), ← Nat.cast_succ,
    show i.val.succ = a by dsimp [i]; omega] at hz
  exact hz

include S in
theorem nonneg (i : Fin s) : 0 ≤ x i := by
  obtain ⟨j, t, l, _, he⟩ := S.pairs i
  exact he ▸ ((S.chain j).valid.1 t).2.2.2 l

include S hr gap hw

include hext in
/-- If no small pair reaches the gap, all signed coordinates above the
content cut are high and every remaining absolute coordinate is low. -/
theorem small_pair_reaches
    (hsep : ¬ ∀ i, (h ≤ c i → h ≤ v i) ∧ (c i < h → |v i| ≤ ℓ)) :
    ∃ i, k i ≤ 1 ∧ h ≤ x i + ((k i : ℝ) + 1) / 2 := by
  by_contra hn
  apply hsep
  intro i
  obtain ⟨j, t, ht, hx⟩ := S.coordinates i
  let T := S.chain j
  have hsmall (u) (hu : T.center u ≤ 1) : ¬ T.d.Reaches u (h + T.shift) := by
    rintro ⟨l, hl⟩
    obtain ⟨r, ht, he⟩ := (S.allocation j u l).resolve_left (fun h ↦ hu.not_gt (hext _ h))
    have hr := ht.trans (hr r)
    have hk : (k r : ℝ) ≤ 1 := by linarith
    refine hn ⟨r, by exact_mod_cast hk, ?_⟩
    change h + T.shift ≤ (T.d.block u).content + _ at hl
    change (T.d.block u).content - T.shift = _ at hr
    rw [he] at hl
    linarith
  have hsafe (u) (hu : T.center u ≤ 1) : T.center u ≤ ℓ :=
    T.center_le_of_not_reaching gap u (by linarith [gap.width, gap.nonneg]) (hsmall u hu)
  rcases T.separation gap (hw j) hsafe with hh | ⟨hl, hn'⟩
  · have hci := unitaryBlock_center_high T.d T.valid T.shift h hh t
    change h ≤ T.center t at hci
    exact ⟨fun _ ↦ by simpa [T] using hh _ hx, fun hlt ↦ False.elim (by linarith)⟩
  · have ha := unitary_translated_spectrum_bound_of_no_reaches T.d T.valid
      (fun u ↦ sub_nonneg.mp (T.positive u).le) hl (T.avoids gap).2
      (fun u ↦ (le_or_gt (T.center u) 1).elim (hsmall u) (hn' u))
    have hci := hl t
    change (T.d.block t).content - T.shift = c i at ht
    exact ⟨fun _ ↦ False.elim (by linarith [gap.width]), fun _ ↦ by simpa [T] using ha _ hx⟩

omit hw in
/-- The residual spectrum inherits the ambient gap. The adjoined zero
is allowed even when it is not an actual spectral coordinate. -/
theorem residual_gap [Finite ι] (hfixed : ∀ j : ℕ, 0 < j → j ≤ m → ∃ i, |v i| = j)
    (hu : ∃ i, k i ≤ 1 ∧ h ≤ x i + ((k i : ℝ) + 1) / 2) :
    ∃ b, AbsoluteSpectralGap (residualSpectrum k x m) ℓ b ∧ h ≤ b ∧
      ∀ z ∈ residualSpectrum k x m, h ≤ z → b ≤ z := by
  classical
  let R := residualSpectrum k x m
  have hsub : R ⊆ insert 0 (Set.range fun i ↦ |v i|) := by
    rintro z (⟨j, hj, rfl⟩ | ⟨i, hline⟩)
    · rcases Nat.eq_zero_or_pos j with rfl | hp
      · exact Or.inl (by simp)
      · exact Or.inr (hfixed j hp hj)
    · obtain ⟨j, t, l, hc, he⟩ := S.pairs i
      have hc := hc.trans (hr i)
      change ((S.chain j).d.block t).content - (S.chain j).shift = _ at hc
      apply Or.inr
      rcases hline with rfl | rfl
      · have hm := (S.chain j).spectrum _ ⟨t, Or.inl ⟨l, Or.inl rfl⟩⟩
        have hx := S.nonneg i
        rwa [add_sub_right_comm, he, hc, add_comm, abs_of_nonneg (by positivity)] at hm
      · have hm := (S.chain j).spectrum _ ⟨t, Or.inl ⟨l, Or.inr rfl⟩⟩
        rwa [sub_right_comm, he, hc, abs_sub_comm] at hm
  let A := {z ∈ R | h ≤ z}
  have hfin : A.Finite := ((Set.finite_range (fun i ↦ |v i|)).insert 0).subset
    (fun _ hz ↦ hsub hz.1)
  have hne : A.Nonempty := by
    obtain ⟨i, _, hi⟩ := hu
    exact ⟨_, Or.inr ⟨i, Or.inl rfl⟩, hi⟩
  obtain ⟨b, hb, hmin⟩ := Set.exists_min_image A id hfin hne
  have hle (z) (hz : z ∈ R) (hhigh : h ≤ z) : b ≤ z := hmin z ⟨hz, hhigh⟩
  refine ⟨b, ⟨gap.nonneg, gap.width.trans_le hb.2, hb.1, ?_⟩, hb.2, hle⟩
  intro z hz
  rcases hsub hz with h0 | hv
  · exact Or.inl (h0 ▸ gap.nonneg)
  · exact (gap.separates z hv).imp_right (hle z hz)

/-- The larger line weights have low upper endpoints. For ℓ < 1 this
follows from m = 0. Otherwise the prescribed boundary direction applies. -/
theorem large_endpoints (hm : (m : ℝ) ≤ ℓ) (hbound : ∀ i, k i ≤ 2 * m + 1)
    (i : Fin s) (hi : 1 < k i) : x i + ((k i : ℝ) + 1) / 2 ≤ ℓ := by
  have hb : (k i : ℝ) ≤ 2 * m + 1 := by exact_mod_cast hbound i
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by have := hbound i; omega)
  obtain ⟨j, t, l, hc, he⟩ := S.pairs i
  have hc := hc.trans (hr i)
  let T := S.chain j
  have hlarge : 1 < T.center t := by
    have : (1 : ℝ) < k i := by exact_mod_cast hi
    linarith
  rcases T.separation gap (hw j) (fun u hu ↦ hu.trans (hm'.trans hm)) with hh | ⟨_, hreach⟩
  · have ht := unitaryBlock_center_high T.d T.valid T.shift h hh t
    change h ≤ T.center t at ht
    linarith [gap.width]
  · have hlow := ((T.avoids gap).2 _ ⟨t, Or.inl ⟨l, Or.inl rfl⟩⟩).resolve_right
      (fun hhigh ↦ hreach t hlarge ⟨l, hhigh⟩)
    change (T.d.block t).content - T.shift = _ at hc
    rw [he] at hlow
    linarith

include hext in
/-- The moving set is exactly the one prescribed in the final proof
of Section 5, and the ray starts at the given exponents. -/
theorem deformation [Finite ι] (hfixed : ∀ j : ℕ, 0 < j → j ≤ m → ∃ i, |v i| = j)
    (hbound : ∀ i, k i ≤ 2 * m + 1)
    (hsep : ¬ ∀ i, (h ≤ c i → h ≤ v i) ∧ (c i < h → |v i| ≤ ℓ)) :
    ∃ F : QuaternionicDeformationParameters s m k, F.exponentsAt 0 = x ∧
      F.cutoff = ℓ ∧ ∀ i, i ∈ F.moving ↔ k i ≤ 1 ∧ h ≤ x i + ((k i : ℝ) + 1) / 2 := by
  obtain ⟨b, hg, hb, hmin⟩ := S.residual_gap hr gap hfixed (S.small_pair_reaches hr hext gap hw hsep)
  have hm := fixed_string_bound hg m (fun j hj ↦ Or.inl ⟨j, hj, rfl⟩)
  have hl := S.large_endpoints hr gap hw hm hbound
  let I := Finset.univ.filter (fun i ↦ k i ≤ 1 ∧ b ≤ x i + ((k i : ℝ) + 1) / 2)
  have mem (i) : i ∈ I ↔ k i ≤ 1 ∧ b ≤ x i + ((k i : ℝ) + 1) / 2 := by simp [I]
  obtain ⟨i, hi⟩ := (exists_moving_line k x S.nonneg hg hl).2
  refine ⟨⟨x, I, ⟨i, (mem i).mpr hi⟩, ℓ, S.nonneg, hm,
      fun j hj ↦ ((mem j).mp hj).1,
      fun j hj ↦ fixed_line_bound k x hg hl j (mt (mem j).mpr hj),
      fun j hj ↦ (moving_line_bound k x hg j ((mem j).mp hj).2).1,
      fun j hj ↦ (moving_line_bound k x hg j ((mem j).mp hj).2).2⟩, ?_, rfl, ?_⟩
  · funext j
    simp [QuaternionicDeformationParameters.exponentsAt]
  · intro j
    exact (mem j).trans (and_congr_right' ⟨hb.trans, hmin _ (Or.inr ⟨j, Or.inl rfl⟩)⟩)

end QuaternionicSpectrum
end ClassicalFPP.SectionFive
