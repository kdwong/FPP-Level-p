import ClassicalFPP.SectionFourCoarseBoundarySelection
import ClassicalFPP.SectionFourChainDirectionalRows
import ClassicalFPP.ExternalUnitarySignatures

/-! Safe exterior witnesses selected by the prescribed lowered row. -/

noncomputable section
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private theorem level_surjective {n : ℕ} (s : Fin n → ℝ) (a : ℝ)
    (i : Fin n) (hi : s i = a) : ∃ t, contentLevelIndex s a t = i := by
  let S := contentLevelIndexSet s a
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  exact ⟨(S.orderIsoOfFin rfl).symm ⟨i, hiS⟩,
    congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨i, hiS⟩)⟩

private theorem negative_surjective {n : ℕ} (s : Fin n → ℝ)
    (i : Fin n) (hi : s i = -1) : ∃ t, contentNegativeLevelIndex s 1 t = i := by
  obtain ⟨t, ht⟩ := level_surjective s (-1) i hi
  exact ⟨t.rev, by simpa only [contentNegativeLevelIndex, Fin.rev_rev] using ht⟩

private theorem sign_one_pos {x : ℝ} (h : Real.sign x = 1) : 0 < x := by
  by_contra hn
  rcases lt_or_eq_of_le (le_of_not_gt hn) with hx | hx
  · rw [Real.sign_of_neg hx] at h; norm_num at h
  · rw [hx, Real.sign_zero] at h; norm_num at h

private theorem sign_neg_one_neg {x : ℝ} (h : Real.sign x = -1) : x < 0 := by
  have hp : Real.sign (-x) = 1 := by rw [Real.sign_neg, h]; norm_num
  linarith [sign_one_pos hp]

private theorem lowest_top_mono_blocks {p q : ℕ} (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (i₀ i : Fin p) (h : d.topBlock i₀ ≤ d.topBlock i) : d.lowestWeight.top i₀ ≤ d.lowestWeight.top i := by
  rcases le_total i i₀ with hi | hi
  · exact hd.2.2.2.2.2.2.1 hi
  · have he := le_antisymm h (hd.2.2.2.2.1 hi)
    simp only [UnitaryBlockDatum.lowestWeight, he]
    exact le_rfl

private theorem lowest_bottom_mono_blocks {p q : ℕ} (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (i₀ i : Fin q) (h : d.bottomBlock i₀ ≤ d.bottomBlock i) : d.lowestWeight.bottom i₀ ≤ d.lowestWeight.bottom i := by
  rcases le_total i i₀ with hi | hi
  · exact hd.2.2.2.2.2.2.2.1 hi
  · have he := le_antisymm h (hd.2.2.2.2.2.1 hi)
    simp only [UnitaryBlockDatum.lowestWeight, he]
    exact le_rfl

variable {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
local notation "c" => signedContent μ
local notation "s" => signContentGrading c
local notation "p" => (contentLevelIndexSet s 1).card
local notation "q" => (contentLevelIndexSet s (-1)).card
variable (d : UnitaryBlockDatum
    (contentLevelIndexSet (signContentGrading (signedContent μ)) 1).card
    (contentLevelIndexSet (signContentGrading (signedContent μ)) (-1)).card)
  (hd : d.IsValid)
  (hlocal : contentLocalTwistedWeight (signContentGrading (signedContent μ)) 1 μ = d.lowestWeight)
include hμ hd hlocal

theorem coarseBlock_top_strict_propagates (i₀ i : Fin p)
    (hblock : d.topBlock i₀ ≤ d.topBlock i)
    (hfree : ∀ a, contentLevelIndex s 1 i₀ < a → μ a < μ (contentLevelIndex s 1 i₀))
    (hstrict : UnitaryWeight.LowerStrict d.lowestWeight.top i) :
    ∀ a, contentLevelIndex s 1 i < a → μ a < μ (contentLevelIndex s 1 i) := by
  have hv := lowest_top_mono_blocks d hd i₀ i hblock
  rw [← hlocal, coarse_contentLocalTwistedWeight_top s (signContentGrading_values c) μ i₀,
    coarse_contentLocalTwistedWeight_top s (signContentGrading_values c) μ i] at hv
  have hvZ : μ (contentLevelIndex s 1 i₀) ≤ μ (contentLevelIndex s 1 i) := by
    exact_mod_cast (by linarith : (μ (contentLevelIndex s 1 i₀) : ℝ) ≤ μ (contentLevelIndex s 1 i))
  apply lowerStrict_propagates_on_positive μ hμ (contentLevelIndex s 1 i₀) _
    (sign_one_pos (contentLevelIndex_level s 1 i₀)) hfree hvZ
  intro a ha hc
  obtain ⟨u, rfl⟩ := level_surjective s 1 a (Real.sign_of_pos hc)
  have hu : i < u := (contentLevelIndex s 1).lt_iff_lt.mp ha
  have hs := hstrict u hu
  rw [← hlocal, coarse_contentLocalTwistedWeight_top s (signContentGrading_values c) μ u,
    coarse_contentLocalTwistedWeight_top s (signContentGrading_values c) μ i] at hs
  exact_mod_cast (by linarith : (μ (contentLevelIndex s 1 u) : ℝ) < μ (contentLevelIndex s 1 i))

theorem coarseBlock_bottom_strict_propagates (j₀ j : Fin q)
    (hblock : d.bottomBlock j₀ ≤ d.bottomBlock j)
    (hfree : ∀ a, a < contentNegativeLevelIndex s 1 j₀ → μ (contentNegativeLevelIndex s 1 j₀) < μ a)
    (hstrict : UnitaryWeight.LowerStrict d.lowestWeight.bottom j) :
    ∀ a, a < contentNegativeLevelIndex s 1 j → μ (contentNegativeLevelIndex s 1 j) < μ a := by
  have hv := lowest_bottom_mono_blocks d hd j₀ j hblock
  rw [← hlocal, coarse_contentLocalTwistedWeight_bottom s (signContentGrading_values c) μ j₀,
    coarse_contentLocalTwistedWeight_bottom s (signContentGrading_values c) μ j] at hv
  have hvZ : μ (contentNegativeLevelIndex s 1 j) ≤ μ (contentNegativeLevelIndex s 1 j₀) := by
    exact_mod_cast (by linarith : (μ (contentNegativeLevelIndex s 1 j) : ℝ) ≤ μ (contentNegativeLevelIndex s 1 j₀))
  apply raiseStrict_propagates_on_negative μ hμ (contentNegativeLevelIndex s 1 j₀) _
    (sign_neg_one_neg (contentNegativeLevelIndex_level s 1 j₀)) hfree hvZ
  intro a ha hc
  obtain ⟨u, rfl⟩ := negative_surjective s a (Real.sign_of_neg hc)
  have hu : j < u := Fin.rev_lt_rev.mp ((contentLevelIndex s (-1)).lt_iff_lt.mp ha)
  have hs := hstrict u hu
  rw [← hlocal, coarse_contentLocalTwistedWeight_bottom s (signContentGrading_values c) μ u,
    coarse_contentLocalTwistedWeight_bottom s (signContentGrading_values c) μ j] at hs
  exact_mod_cast (by linarith : (μ (contentNegativeLevelIndex s 1 j) : ℝ) < μ (contentNegativeLevelIndex s 1 u))

section Exterior

universe u
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation]
  (F : UnitarySignatureContext P
    (contentLevelIndexSet (signContentGrading (signedContent μ)) 1).card
    (contentLevelIndexSet (signContentGrading (signedContent μ)) (-1)).card)

/-- The prescribed exterior theorem supplies a witness with actual ambient
outer inequalities. Only such witnesses need to be excluded. -/
theorem coarse_no_reaching_of_prescribed_exterior
    (hexterior : F.PrescribedExteriorBoundaryStatement)
    (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (hfund : d.IsFundamental) (hH : H.toForm.Nondegenerate)
    (hlowest : F.IsLowest d d.lowestWeight) (hpos : F.PositiveOn d H d.lowestWeight)
    {ℓ h : ℝ} (hgap : d.AvoidsGap ℓ h) (hcentres : ∀ k, (d.block k).content ≤ ℓ)
    (hno : ∀ ε i j, IsFoldedRowDominant μ
      (unfoldedDirectionalWeight μ ε (contentLevelIndex s 1 i) (contentNegativeLevelIndex s 1 j)) →
        ¬ F.DirectionalWitness d H ε i j) :
    ∀ k, ¬ d.Reaches k h := by
  cases n with
  | zero =>
    intro k hk
    obtain ⟨t, _⟩ := hk
    have hp0 : (contentLevelIndexSet (signContentGrading (signedContent μ)) 1).card = 0 := by
      have h := Finset.card_le_univ (contentLevelIndexSet (signContentGrading (signedContent μ)) 1)
      simpa only [Fintype.card_fin, Nat.le_zero] using h
    have hsize := hd.2.2.1 k
    have hle := Finset.card_le_univ (Finset.univ.filter (fun i ↦ d.topBlock i = k))
    simp only [Fintype.card_fin] at hle
    rw [hsize] at hle
    have hz : (d.block k).topSize = 0 := Nat.eq_zero_of_le_zero (hle.trans_eq hp0)
    have := t.isLt
    simp [hz] at this
  | succ n =>
    intro k hk
    have hk' := hk
    obtain ⟨t, _⟩ := hk'
    have hmin : 0 < min (d.block k).topSize (d.block k).bottomSize :=
      lt_of_le_of_lt (Nat.zero_le t.val) t.isLt
    have hr : 0 < (d.block k).topSize := lt_of_lt_of_le hmin (Nat.min_le_left _ _)
    have hs : 0 < (d.block k).bottomSize := lt_of_lt_of_le hmin (Nat.min_le_right _ _)
    have hmono := signContentGrading_antitone (signedContent μ) (signedContent_antitone μ hμ)
    have hentry : ∀ a : Fin n, (signContentGrading (signedContent μ)) a.castSucc ≠ 1 → (signContentGrading (signedContent μ)) a.succ = 1 →
        1 < (signedContent μ) a.castSucc - (signedContent μ) a.succ := by
      intro a ha hb
      have hm := hmono a.castSucc_le_succ
      rw [hb] at hm
      rcases signContentGrading_values (signedContent μ) a.castSucc with he | he | he
      · rw [he] at hm; linarith
      · rw [he] at hm; linarith
      · exact False.elim (ha he)
    have hexit : ∀ a : Fin n, (signContentGrading (signedContent μ)) a.castSucc = -1 → (signContentGrading (signedContent μ)) a.succ ≠ -1 →
        1 < (signedContent μ) a.castSucc - (signedContent μ) a.succ := by
      intro a ha hb
      have hm := hmono a.castSucc_le_succ
      rw [ha] at hm
      rcases signContentGrading_values (signedContent μ) a.succ with he | he | he
      · exact False.elim (hb he)
      · rw [he] at hm; linarith
      · rw [he] at hm; linarith
    rcases coarseBlock_exists_safe_lowered_row μ hμ d hd hlocal k hr hs with
      ⟨i₀, hi₀, hstrict₀, hfree₀⟩ | ⟨j₀, hj₀, hstrict₀, hfree₀⟩
    · obtain ⟨a, b, i, j, hka, _, _, _, hdir, hstrict, hw⟩ :=
        hexterior d k .minus H ℓ h hd hfund hH hlowest hpos hgap hcentres hk ⟨i₀, hi₀, hstrict₀⟩
      change d.topBlock i = a ∧ d.bottomBlock j = b at hdir
      change UnitaryWeight.LowerStrict d.lowestWeight.top i ∧
        UnitaryWeight.RaiseStrict d.lowestWeight.bottom j at hstrict
      have hfree := coarseBlock_top_strict_propagates μ hμ d hd hlocal i₀ i
        (by rw [hi₀, hdir.1]; exact hka) hfree₀ hstrict.1
      have hdom : ((contentLocalTwistedWeight (signContentGrading (signedContent μ)) 1 μ).shift .minus i j).IsDominantIntegral := by
        rw [hlocal]
        exact hw.1.1
      exact hno .minus i j
        (unitary_minus_outer_rows_of_chain_exit μ hμ (signContentGrading (signedContent μ)) 1 zero_lt_one i j hfree hexit hdom) hw
    · obtain ⟨a, b, i, j, hka, _, _, _, hdir, hstrict, hw⟩ :=
        hexterior d k .plus H ℓ h hd hfund hH hlowest hpos hgap hcentres hk ⟨j₀, hj₀, hstrict₀⟩
      change d.topBlock i = b ∧ d.bottomBlock j = a at hdir
      change UnitaryWeight.RaiseStrict d.lowestWeight.top i ∧
        UnitaryWeight.LowerStrict d.lowestWeight.bottom j at hstrict
      have hfree := coarseBlock_bottom_strict_propagates μ hμ d hd hlocal j₀ j
        (by rw [hj₀, hdir.2]; exact hka) hfree₀ hstrict.2
      have hdom : ((contentLocalTwistedWeight (signContentGrading (signedContent μ)) 1 μ).shift .plus i j).IsDominantIntegral := by
        rw [hlocal]
        exact hw.1.1
      exact hno .plus i j
        (unitary_plus_outer_rows_of_chain_entry μ hμ (signContentGrading (signedContent μ)) 1 zero_lt_one i j hfree hentry hdom) hw

end Exterior
end ClassicalFPP.SectionFour
