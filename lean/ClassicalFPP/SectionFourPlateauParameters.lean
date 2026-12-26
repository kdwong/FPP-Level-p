import ClassicalFPP.SectionFourFineStages
import ClassicalFPP.SectionFourOrderedBlockGrading
import ClassicalFPP.SectionFourConclusionAtCut
import ClassicalFPP.SectionFourPlateauSpectralBound
import Batteries.Tactic.OpenPrivate

/-! The actual ordinary line characters and the common fine parameter. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

open private proposition45_whole_rank proposition45_whole_central
  from ClassicalFPP.SectionFourProposition45Proof

private theorem hasLines_of_labels {α : Type} [Fintype α] [DecidableEq α]
    (d : RealFineSupport) (S : Finset α) (x : α → ℝ)
    (he : d.lines = Finset.univ.val.map (fun i ↦ (decide (i ∈ S), x i))) :
    d.HasLines ⟨α, x, S⟩ := by
  refine ⟨inferInstance, he.trans (Multiset.map_congr rfl ?_)⟩
  intro i _
  by_cases hi : i ∈ S <;> simp [hi]

private theorem counts_of_labels {α : Type} [Fintype α] [DecidableEq α]
    (d : RealFineSupport) (S : Finset α) (x : α → ℝ) {j b : ℕ}
    (he : d.lines = Finset.univ.val.map (fun i ↦ (decide (i ∈ S), x i)))
    (hj : S.card = j) (hn : Fintype.card α = j + b) : d.Counts j b := by
  unfold RealFineSupport.Counts
  rw [he, Multiset.filter_map, Multiset.card_map, Multiset.card_map]
  have ht : (Finset.univ.filter fun i ↦ decide (i ∈ S) = true) = S := by ext; simp
  change (Finset.univ.filter fun i ↦ decide (i ∈ S) = true).card = j ∧ _
  rw [ht]
  exact ⟨hj, by simpa using hn⟩

def CentralShape {r : ℕ} (η : Fin r → ℤ) (s j b : ℕ) : Prop :=
  ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1

theorem fineCompact_dual {r : ℕ} (μ : Fin r → ℤ) (d : RealFineSupport)
    (h : d.compact = Finset.univ.val.map (signedContent μ)) :
    d.dual.compact = Finset.univ.val.map (signedContent (dualWeight μ)) := by
  rw [RealFineSupport.dual_compact, h, Multiset.map_map]
  conv_lhs => rw [← Multiset.map_univ_val_equiv (Fin.revPerm : Equiv.Perm (Fin r)), Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ (dualWeight_signedContent μ i).symm

/-- A second dominant ordinary presentation of the central factor,
obtained from its fine character. Its discrete planes all have degree
two, its residual group has rank zero and its line twist is trivial. -/
theorem central_ordinary_presentation {r s j b : ℕ}
    {Y : GKModule.{0} (originalSymplecticCartanPair r).pairCoordinates}
    {paramRel : SymplecticParameterRelation} {Δ : DiscreteSeriesParameter}
    (hord : OrdinaryCorrespondenceStatement paramRel Δ)
    (η : Fin r → ℤ) (hlen : 2 * s + j + b = r) (hf : CentralShape η s j b)
    {d : RealFineSupport} (hd : paramRel r Y d)
    (hc : d.compact = Finset.univ.val.map (signedContent η)) (hn : ∀ z ∈ d.lines, 0 ≤ z.2) :
    OrdinaryRealLines Y d.lines := by
  obtain ⟨x, y, counts, hlen', hprof⟩ := d.central_profile η hlen hf hc
  let k : Fin s → ℕ := fun _ ↦ 2
  have hk : ∀ i, 2 ≤ k i := fun _ ↦ le_rfl
  obtain ⟨hs, t, ht, planes, labels, twist⟩ := d.ordinary_parameters hk hprof counts
  have hnn : ∀ i, 0 ≤ (t i).re := by
    rintro (i | i)
    · exact d.dominant (((k i : ℝ) - 1) / 2, (t (.inl i)).re)
        (by rw [planes]; exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ i)))
    · exact hn (i.isLeft, (t (.inr i)).re)
        (by rw [labels]; exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ i)))
  let e₀ : EnlargedCompactWeight.Coordinates s x y 0 ≃ Fin r :=
    Fintype.equivOfCardEq (by simp [EnlargedCompactWeight.Coordinates]; omega)
  let e := ordinarySplitFrame e₀
  obtain ⟨g, hg, hi, hlt⟩ := exists_positive_order_refinement (fun i ↦ (t i).re)
  have ho : ∀ i u, g i < g u → (t i).re ≤ (t u).re :=
    fun i u h ↦ le_of_not_gt fun h' ↦ h.not_ge (hlt u i h').le
  let H := GKModule.trivialCoefficients (originalSymplecticCartanPair 0).pairCoordinates
    (ModuleCat.of ℂ ℂ)
  have h₀ : HasDiscreteParameter Δ 0 H d.single := by
    rw [HasDiscreteParameter, if_pos rfl, hs]
    exact ⟨by simp [holomorphicParameter], ⟨CategoryTheory.Iso.refl _⟩⟩
  rw [labels]
  exact .flag k hk e g hg hi t ht hnn ho
    (hord r Y d hd 0 s x y 1 k hk H h₀ t ht hnn planes twist e g hg hi ho)

private theorem normalLines_parameters {r : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    {Y : HarishChandraAction (originalSymplecticCartanPair r) W} {η : Fin r → ℤ} {hη : Antitone η}
    {paramRel : SymplecticParameterRelation} {d : RealFineSupport} {L : OrdinaryLines}
    {Δ : DiscreteSeriesParameter} (hord : OrdinaryCorrespondenceStatement paramRel Δ)
    (hu : RealLineSupportUniqueness) (hd : paramRel r Y.toGKModule d)
    (hc : d.compact = Finset.univ.val.map (signedContent η)) (hn : ∀ z ∈ d.lines, 0 ≤ z.2)
    (h : NormalLines Y η hη L) :
    d.HasLines L ∧ ∃ s j b, d.Counts j b ∧ 2 * s + j + b = r ∧ CentralShape η s j b := by
  obtain ⟨s, j, b, hlen, hf, h⟩ := h
  have presentation := central_ordinary_presentation hord η hlen hf hd hc hn
  split at h
  · rename_i hp
    obtain ⟨J, Z, S, ν, hJ, hdom, hc, hreal, hpos, hZ, hq, rfl⟩ := h
    have he := hu r _ _ _ presentation (.linear s j b (by omega) hp η hη hlen hf
      (fun _ ↦ 2) J Z S ν hJ (fun _ ↦ le_rfl) hdom hreal hpos hZ hq)
    have hn := (Fintype.card_congr (centralOrdinaryLineEquiv s (by omega) hlen)).symm.trans (Fintype.card_fin _)
    refine ⟨hasLines_of_labels d S _ he, s, j, b, counts_of_labels d S _ he hc hn, hlen, hf⟩
  · rename_i hp
    obtain ⟨S, ν, hdom, hreal, hq, rfl⟩ := h
    have he := hu r _ _ _ presentation (.principal j S ν hdom hreal hq)
    refine ⟨hasLines_of_labels d S.val _ he, s, j, b, counts_of_labels d S.val _ he S.property
      (by rw [Fintype.card_fin]; omega), hlen, hf⟩

private theorem orientedLines_parameters {r k : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    {Y : HarishChandraAction (originalSymplecticCartanPair r) W} {η : Fin r → ℤ} {hη : Antitone η}
    {paramRel : SymplecticParameterRelation} {d : RealFineSupport} {L : OrdinaryLines}
    (srv : SymplecticParameterLaws paramRel) {Δ : DiscreteSeriesParameter}
    (hord : OrdinaryCorrespondenceStatement paramRel Δ) (hu : RealLineSupportUniqueness)
    (hd : paramRel r Y.toGKModule d)
    (hc : d.compact = Finset.univ.val.map (signedContent η)) (hn : ∀ z ∈ d.lines, 0 ≤ z.2)
    (h : OrientedLines Y η hη L)
    (ν : Fin k → ℤ) (e : k = r) (he : ∀ i, ν i = η (Fin.cast e i)) :
    d.HasLines L ∧ ∃ s j b, d.Counts j b ∧ 2 * s + j + b = k ∧
      (CentralShape ν s j b ∨ CentralShape (dualWeight ν) s j b) := by
  subst k
  have : ν = η := funext he
  subst ν
  rcases h with h | h
  · obtain ⟨hL, s, j, b, hc, hl, hf⟩ := normalLines_parameters hord hu hd hc hn h
    exact ⟨hL, s, j, b, hc, hl, Or.inl hf⟩
  obtain ⟨hL, s, j, b, hc, hl, hf⟩ :=
    normalLines_parameters (Y := centralDualHarishChandraAction r Y) hord hu (srv.dual r _ d hd)
      (fineCompact_dual η d hc) hn h
  exact ⟨hL, s, j, b, hc, hl, Or.inr hf⟩

def RealFineSupport.ChainBound {r : ℕ} (d : RealFineSupport) (μ : Fin r → ℤ) (ℓ : ℝ) : Prop :=
  ∀ a z, (a, z) ∈ d.blocks → ∃ i, |signedContent μ i| = a ∧
    ∀ u, |contentChainGrading (signedContent μ) (signedContent μ u)| =
      |contentChainGrading (signedContent μ) (signedContent μ i)| → |signedContent μ u| ≤ 1 → z ≤ ℓ

theorem RealFineSupport.ChainBound.dual {r : ℕ} {d : RealFineSupport} {μ : Fin r → ℤ} {ℓ : ℝ}
    (hc : d.ChainBound μ ℓ) : d.dual.ChainBound (dualWeight μ) ℓ := by
  have hset : positiveContentValues (signedContent (dualWeight μ)) =
      positiveContentValues (signedContent μ) := by
    ext t
    simp only [positiveContentValues, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and, dualWeight_signedContent, abs_neg]
    exact and_congr_left' ⟨fun ⟨i,hi⟩ ↦ ⟨i.rev, hi⟩, fun ⟨i,hi⟩ ↦ ⟨i.rev, by simpa using hi⟩⟩
  have hg : contentChainGrading (signedContent (dualWeight μ)) = contentChainGrading (signedContent μ) :=
    congrArg contentChainStep hset
  intro a z hz
  rw [RealFineSupport.dual_blocks] at hz
  obtain ⟨i, hi, hb⟩ := hc a z hz
  refine ⟨i.rev, by simp [dualWeight_signedContent, hi], fun u hu hsmall ↦ hb u.rev ?_ ?_⟩
  · simpa only [hg, dualWeight_signedContent, contentChainGrading_odd, abs_neg, Fin.rev_rev] using hu
  · simpa only [dualWeight_signedContent, abs_neg] using hsmall

variable {m : ℕ}
local notation "n" => Nat.succ m
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "B" => originalNativeFullWeightBasis n
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable (μ : Fin (Nat.succ m) → ℤ) (hμ : Antitone μ)
    (X : HarishChandraAction (originalSymplecticCartanPair (Nat.succ m)) V)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (Nat.succ m))) (hX : X.IsIrreducible)
    (hδ : (originalNativeCompactWeightData (Nat.succ m)).IsLowest X.compactAction δ)
    (hw : (originalNativeCompactWeightData (Nat.succ m)).IsHighestWeight δ (originalNativeCompactWeight (Nat.succ m) (fun i ↦ (μ i : ℂ))))

theorem selectedLines_parameters (h23 : Theorem23Statement P) {paramRel : SymplecticParameterRelation}
    (hp : Theorem23PacketStagesStatement P) (srv : SymplecticParameterLaws paramRel)
    {Δ : DiscreteSeriesParameter} (hord : OrdinaryCorrespondenceStatement paramRel Δ)
    (hu : RealLineSupportUniqueness)
    {d : RealFineSupport} (hd : paramRel n X.toGKModule d)
    (hcpt : d.compact = Finset.univ.val.map (signedContent μ)) (hn : ∀ z ∈ d.lines, 0 ≤ z.2)
    (L : OrdinaryLines)
    (hL : SelectedLines μ hμ X δ hX hδ hw h23 L) :
    d.HasLines L ∧ ∃ s j b, d.Counts j b ∧ 2 * s + j + b = centralRank μ ∧
      (CentralShape (centralWeight μ) s j b ∨ CentralShape (dualWeight (centralWeight μ)) s j b) := by
  by_cases hc : centralContentValue ∘ signedContent μ ≠ 0
  · simp only [SelectedLines, dif_pos hc] at hL
    obtain ⟨S, hs⟩ := hL
    have hS := srv.stages n μ hμ V X δ hX hδ hw h23 hp d hd centralContentValue
      centralContentValue_monotone centralContentValue_odd hc S
    have hr : (d.restrict centralContentValue).compact =
        Finset.univ.val.map (signedContent (centralContentFactorWeight μ)) := by
      let c := centralContentValue ∘ signedContent μ
      have ha : Finset.univ.val.map (contentLevelIndex c 0) = (contentLevelIndexSet c 0).val :=
        congrArg Finset.val (Finset.map_orderEmbOfFin_univ (contentLevelIndexSet c 0) rfl)
      rw [d.restrict_compact _ centralContentValue_odd, hcpt, Multiset.filter_map]
      change (contentLevelIndexSet c 0).val.map (signedContent μ) = _
      rw [← ha, Multiset.map_map]
      exact Multiset.map_congr rfl fun i _ ↦ (centralContentFactor_signedContent μ hμ i).symm
    exact orientedLines_parameters srv hord hu hS hr hn hs (centralWeight μ) (centralContentValue_zero_card μ).symm
      (fun i ↦ by simp [centralContentFactorWeight])
  · simp only [SelectedLines, dif_neg hc] at hL
    have he := not_ne_iff.mp hc
    exact orientedLines_parameters srv hord hu hd hcpt hn hL (centralWeight μ) (proposition45_whole_rank μ he)
      (proposition45_whole_central μ he)

/-- A small absolute content on a chain bounds the centre of every
one of its blocks and hence its actual restored coordinate. -/
theorem fineParameters_chain_bound (h23 : Theorem23Statement P)
    (hpacket : Theorem23PacketStagesStatement P)
    (hU : ∀ (f : Fin n → ℝ) (a : ℝ) (ha : 0 < a), (∃ i, |f i| = a) → ContentLevelUnitaryTheorems f a ha)
    (H : X.InvariantHermitianForm) (hH : H.Nondegenerate) (hp : H.PositiveOnFirstNoncompactLevel D)
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hχ : X.HasInfinitesimalCharacter ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ))
    (hr : ∀ i, ((B).repr Λ i).im = 0) {ℓ h : ℝ}
    (gap : AbsoluteSpectralGap (Set.range fun i ↦ |((B).repr Λ i).re|) ℓ h)
    (d : RealFineSupport) (hb : HasRestoredCoordinates μ hμ X δ hX hδ hw h23 d) :
    d.ChainBound μ ℓ := by
  intro y z hz
  by_cases hc : signedContent μ ≠ 0
  case neg =>
    simp only [HasRestoredCoordinates, dif_neg hc] at hb
    simp [hb] at hz
  simp only [HasRestoredCoordinates, dif_pos hc] at hb
  rw [hb] at hz
  obtain ⟨i, hi, he⟩ := Multiset.mem_map.mp hz
  have hi₀ := (Finset.mem_filter.mp (Finset.mem_val.mp hi)).2
  refine ⟨i, congrArg Prod.fst he, ?_⟩
  intro u hu hsmall
  let c := signedContent μ
  let F := contentChainGrading c
  let hm := contentChainGrading_monotone c
  let ho := contentChainGrading_odd c
  let hs := contentChainTransform_ne_zero c hc
  let C := contentTransformBottomLayerCartan n μ hμ F hm ho hs
  let I := contentTransformBottomLayerInput n μ hμ F hm ho hs X δ hX hδ hw
  let J := contentTransformBottomLayerInput n μ hμ id monotone_id (fun _ ↦ rfl) hc X δ hX hδ hw
  let Z := (originalContentBottomLayerInput n μ hμ hc X δ hX hδ hw).selectedLevi h23
  let a := |F (c i)|
  have ha : 0 < a := abs_pos.mpr ((contentChainGrading_ne_zero_iff c i).mpr hi₀)
  have hwidth : 1 < h - ℓ := by linarith only [gap.width]
  have hgap (i) := gap.separates _ (Set.mem_range_self i)
  obtain ⟨raw, chain⟩ := proposition43UnitaryInputs_of_classification n μ hμ X δ hX hδ hw h23 hc hU Λ hχ hr
  obtain ⟨S⟩ := contentTransformSelectedLevi_factors_exist n μ hμ F hm ho hs C X I h23 a ha H hH
  obtain ⟨R⟩ := chain a ha ⟨i, rfl⟩ S
  have hb₀ := contentChain_absolute_spectrum_bound μ hμ hc X I h23 a ha J H hH hp rfl rfl
    Λ hχ hr raw S R gap.nonneg hwidth hgap ⟨u, hu, hsmall⟩
  have hl : |c i| ∈ positiveContentValues c :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, abs_pos.mpr hi₀⟩
  obtain ⟨k, hk⟩ := contentChainUnitary_center_cover μ hμ a ha R.datum R.valid R.local_weight
    |c i| hl (oddMonotone_abs _ hm ho (c i)).symm
  have hk' := unitaryBlock_center_abs_le R.datum R.valid _ ℓ hb₀ k
  rw [hk, abs_abs] at hk'
  have hlt : |c i| < h := by linarith only [hk', gap.width]
  have hbound := contentChain_selected_factor_threshold μ hμ hc X δ hX hδ hw h23 hpacket Z I rfl rfl J rfl
    H hH hp Λ hχ hr raw a ha S R gap.nonneg hwidth hgap i rfl
  exact (congrArg Prod.snd he).symm.trans_le (hbound.2 hlt)

end ClassicalFPP.SectionFour
