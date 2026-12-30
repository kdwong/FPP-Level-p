import ClassicalFPP.SectionFourContentLevelBoundarySelection
import ClassicalFPP.SectionFourContentChainDirectionalRows
import ClassicalFPP.SectionFourContentChainUnitaryFundamental
import ClassicalFPP.ExternalUnitarySignatures

/-! The exterior witness is safe in the same actual chosen-chain module. -/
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

private theorem negative_surjective {n : ℕ} (s : Fin n → ℝ) (a : ℝ)
    (i : Fin n) (hi : s i = -a) : ∃ t, contentNegativeLevelIndex s a t = i := by
  obtain ⟨t, ht⟩ := level_surjective s (-a) i hi
  exact ⟨t.rev, by simpa only [contentNegativeLevelIndex, Fin.rev_rev] using ht⟩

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

private theorem lowerStrict_on_level {n : ℕ} (μ : Fin n → ℤ) (s : Fin n → ℝ) (hs : Antitone s)
    (i₀ i : Fin n) (hgrade : s i₀ = s i)
    (hfree : ∀ x, i₀ < x → μ x < μ i₀) (hvalue : μ i₀ ≤ μ i)
    (hlocal : ∀ x, i < x → s x = s i → μ x < μ i) : ∀ x, i < x → μ x < μ i := by
  intro x hx
  by_cases hi₀x : i₀ < x
  · exact (hfree x hi₀x).trans_le hvalue
  · exact hlocal x hx (le_antisymm (hs hx.le)
      (hgrade ▸ hs (le_of_not_gt hi₀x)))

private theorem raiseStrict_on_level {n : ℕ} (μ : Fin n → ℤ) (s : Fin n → ℝ) (hs : Antitone s)
    (j₀ j : Fin n) (hgrade : s j₀ = s j)
    (hfree : ∀ x, x < j₀ → μ j₀ < μ x) (hvalue : μ j ≤ μ j₀)
    (hlocal : ∀ x, x < j → s x = s j → μ j < μ x) : ∀ x, x < j → μ j < μ x := by
  intro x hx
  by_cases hxj₀ : x < j₀
  · exact hvalue.trans_lt (hfree x hxj₀)
  · exact hlocal x hx (le_antisymm (by rw [← hgrade]; exact hs (le_of_not_gt hxj₀)) (hs hx.le))

section Propagation
variable {n : ℕ} (μ : Fin n → ℤ) (s : Fin n → ℝ) (hs : Antitone s) (a : ℝ) (ha : 0 < a)
variable (d : UnitaryBlockDatum (contentLevelIndexSet s a).card (contentLevelIndexSet s (-a)).card)
  (hd : d.IsValid) (hweight : contentLocalTwistedWeight s a μ = d.lowestWeight)
include hs ha hd hweight

theorem contentLevelBlock_top_strict_propagates
    (i₀ i : Fin (contentLevelIndexSet s a).card) (hblock : d.topBlock i₀ ≤ d.topBlock i)
    (hfree : ∀ x, contentLevelIndex s a i₀ < x → μ x < μ (contentLevelIndex s a i₀))
    (hstrict : UnitaryWeight.LowerStrict d.lowestWeight.top i) :
    ∀ x, contentLevelIndex s a i < x → μ x < μ (contentLevelIndex s a i) := by
  have hv := lowest_top_mono_blocks d hd i₀ i hblock
  rw [← hweight] at hv
  dsimp only [contentLocalTwistedWeight] at hv
  rw [symplecticRadicalWeightCoefficient_positive_level s a ha _ (contentLevelIndex_level s a i₀),
    symplecticRadicalWeightCoefficient_positive_level s a ha _ (contentLevelIndex_level s a i)] at hv
  push_cast at hv
  have hvZ : μ (contentLevelIndex s a i₀) ≤ μ (contentLevelIndex s a i) := by
    exact_mod_cast (by linarith : (μ (contentLevelIndex s a i₀) : ℝ) ≤ μ (contentLevelIndex s a i))
  apply lowerStrict_on_level μ s hs (contentLevelIndex s a i₀) _
    (by rw [contentLevelIndex_level s a i₀, contentLevelIndex_level s a i]) hfree hvZ
  intro x hx hgrade
  obtain ⟨u, rfl⟩ := level_surjective s a x (hgrade.trans (contentLevelIndex_level s a i))
  have h := hstrict u ((contentLevelIndex s a).lt_iff_lt.mp hx)
  rw [← hweight] at h
  dsimp only [contentLocalTwistedWeight] at h
  rw [symplecticRadicalWeightCoefficient_positive_level s a ha _ (contentLevelIndex_level s a u),
    symplecticRadicalWeightCoefficient_positive_level s a ha _ (contentLevelIndex_level s a i)] at h
  push_cast at h
  exact_mod_cast (by linarith : (μ (contentLevelIndex s a u) : ℝ) < μ (contentLevelIndex s a i))

theorem contentLevelBlock_bottom_strict_propagates
    (j₀ j : Fin (contentLevelIndexSet s (-a)).card) (hblock : d.bottomBlock j₀ ≤ d.bottomBlock j)
    (hfree : ∀ x, x < contentNegativeLevelIndex s a j₀ → μ (contentNegativeLevelIndex s a j₀) < μ x)
    (hstrict : UnitaryWeight.LowerStrict d.lowestWeight.bottom j) :
    ∀ x, x < contentNegativeLevelIndex s a j → μ (contentNegativeLevelIndex s a j) < μ x := by
  have hv := lowest_bottom_mono_blocks d hd j₀ j hblock
  rw [← hweight] at hv
  dsimp only [contentLocalTwistedWeight] at hv
  rw [symplecticRadicalWeightCoefficient_negative_level s a ha _ (contentNegativeLevelIndex_level s a j₀),
    symplecticRadicalWeightCoefficient_negative_level s a ha _ (contentNegativeLevelIndex_level s a j)] at hv
  push_cast at hv
  have hvZ : μ (contentNegativeLevelIndex s a j) ≤ μ (contentNegativeLevelIndex s a j₀) := by
    exact_mod_cast (by linarith : (μ (contentNegativeLevelIndex s a j) : ℝ) ≤ μ (contentNegativeLevelIndex s a j₀))
  apply raiseStrict_on_level μ s hs (contentNegativeLevelIndex s a j₀) _
    (by rw [contentNegativeLevelIndex_level s a j₀, contentNegativeLevelIndex_level s a j]) hfree hvZ
  intro x hx hgrade
  obtain ⟨u, rfl⟩ := negative_surjective s a x (hgrade.trans (contentNegativeLevelIndex_level s a j))
  have hu : j < u := Fin.rev_lt_rev.mp ((contentLevelIndex s (-a)).lt_iff_lt.mp hx)
  have h := hstrict u hu
  rw [← hweight] at h
  dsimp only [contentLocalTwistedWeight] at h
  rw [symplecticRadicalWeightCoefficient_negative_level s a ha _ (contentNegativeLevelIndex_level s a u),
    symplecticRadicalWeightCoefficient_negative_level s a ha _ (contentNegativeLevelIndex_level s a j)] at h
  push_cast at h
  exact_mod_cast (by linarith : (μ (contentNegativeLevelIndex s a j) : ℝ) < μ (contentNegativeLevelIndex s a u))
end Propagation

section Exterior
universe u
variable {n : ℕ} (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (a : ℝ) (ha : 0 < a)
local notation "c" => signedContent μ
local notation "F" => contentChainGrading c
local notation "s" => F ∘ c
variable (d : UnitaryBlockDatum
    (contentLevelIndexSet (contentChainGrading (signedContent μ) ∘ signedContent μ) a).card
    (contentLevelIndexSet (contentChainGrading (signedContent μ) ∘ signedContent μ) (-a)).card)
  (hd : d.IsValid) (hweight : contentLocalTwistedWeight
    (contentChainGrading (signedContent μ) ∘ signedContent μ) a μ = d.lowestWeight)
variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation]
  (U : UnitarySignatureContext P
    (contentLevelIndexSet (contentChainGrading (signedContent μ) ∘ signedContent μ) a).card
    (contentLevelIndexSet (contentChainGrading (signedContent μ) ∘ signedContent μ) (-a)).card)
include hμ ha hd hweight

/-- A reaching block in the actual chosen chain yields a forbidden
ambient-dominant witness. Fundamentalness is derived from the chosen chain. -/
theorem contentChain_no_reaching_of_prescribed_exterior
    (hexterior : U.PrescribedExteriorBoundaryStatement)
    (H : (U.representation d).InvariantHermitianForm U.conjugation)
    (hH : H.toForm.Nondegenerate) (hlowest : U.IsLowest d d.lowestWeight)
    (hpos : U.PositiveOn d H d.lowestWeight)
    {ℓ h : ℝ} (hgap : d.AvoidsGap ℓ h) (hcentres : ∀ k, (d.block k).content ≤ ℓ)
    (hno : ∀ ε i j, IsFoldedRowDominant μ (unfoldedDirectionalWeight μ ε
      (contentLevelIndex s a i) (contentNegativeLevelIndex s a j)) → ¬ U.DirectionalWitness d H ε i j) :
    ∀ k, ¬ d.Reaches k h := by
  intro k hk
  have hk' := hk
  obtain ⟨t, _⟩ := hk'
  have hmin : 0 < min (d.block k).topSize (d.block k).bottomSize :=
    lt_of_le_of_lt (Nat.zero_le t.val) t.isLt
  have hr : 0 < (d.block k).topSize := lt_of_lt_of_le hmin (Nat.min_le_left _ _)
  have hs : 0 < (d.block k).bottomSize := lt_of_lt_of_le hmin (Nat.min_le_right _ _)
  obtain ⟨i₀, _⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (fun i ↦ d.topBlock i = k)).card by rw [hd.2.2.1 k]; exact hr)
  have hfund := contentChainUnitary_isFundamental μ hμ a ha d hd hweight
    ⟨contentLevelIndex s a i₀, by rw [contentLevelIndex_level s a i₀, abs_of_pos ha]⟩
  have hmono := (contentChainGrading_monotone c).comp_antitone (signedContent_antitone μ hμ)
  rcases contentLevelBlock_exists_safe_lowered_row μ hμ F (contentChainGrading_monotone c)
    (contentChainGrading_odd c) a ha d hd hweight k hr hs with
    ⟨i₀, hi₀, hstrict₀, hfree₀⟩ | ⟨j₀, hj₀, hstrict₀, hfree₀⟩
  · obtain ⟨b, e, i, j, hkb, _, _, _, hdir, hstrict, hw⟩ :=
      hexterior d k .minus H ℓ h hd hfund hH hlowest hpos hgap hcentres hk ⟨i₀, hi₀, hstrict₀⟩
    change d.topBlock i = b ∧ d.bottomBlock j = e at hdir
    change UnitaryWeight.LowerStrict d.lowestWeight.top i ∧
      UnitaryWeight.RaiseStrict d.lowestWeight.bottom j at hstrict
    have hfree := contentLevelBlock_top_strict_propagates μ s hmono a ha d hd hweight i₀ i
      (by rw [hi₀, hdir.1]; exact hkb) hfree₀ hstrict.1
    have hdom : ((contentLocalTwistedWeight s a μ).shift .minus i j).IsDominantIntegral := by
      rw [hweight]; exact hw.1.1
    exact hno .minus i j (unitary_minus_outer_rows_of_content_chain μ hμ a ha i j hfree hdom) hw
  · obtain ⟨b, e, i, j, hkb, _, _, _, hdir, hstrict, hw⟩ :=
      hexterior d k .plus H ℓ h hd hfund hH hlowest hpos hgap hcentres hk ⟨j₀, hj₀, hstrict₀⟩
    change d.topBlock i = e ∧ d.bottomBlock j = b at hdir
    change UnitaryWeight.RaiseStrict d.lowestWeight.top i ∧
      UnitaryWeight.LowerStrict d.lowestWeight.bottom j at hstrict
    have hfree := contentLevelBlock_bottom_strict_propagates μ s hmono a ha d hd hweight j₀ j
      (by rw [hj₀, hdir.2]; exact hkb) hfree₀ hstrict.2
    have hdom : ((contentLocalTwistedWeight s a μ).shift .plus i j).IsDominantIntegral := by
      rw [hweight]; exact hw.1.1
    exact hno .plus i j (unitary_plus_outer_rows_of_content_chain μ hμ a ha i j hfree hdom) hw
end Exterior
end ClassicalFPP.SectionFour
