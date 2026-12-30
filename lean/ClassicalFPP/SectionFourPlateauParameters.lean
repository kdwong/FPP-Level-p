import AlgebraicFPP.Symplectic.Form
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourFineStages
import ClassicalFPP.SectionFourOrderedBlockGrading
import ClassicalFPP.SectionFourConclusionAtCut
import ClassicalFPP.SectionFourPlateauSpectralBound
import Batteries.Tactic.OpenPrivate

/-! The actual ordinary line characters and the common fine parameter. -/

noncomputable section
open Langlands.HarishChandra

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

/-- Record the labels of the prescribed ordinary quotient itself. -/
private theorem normalLines_labels {r : ℕ}
    {Y : HC.{0} (splitSymplecticPresentation r).pair} {η : Fin r → ℤ} {hη : Antitone η}
    {L : OrdinaryLines} (h : NormalLines Y η hη L) :
    ∃ (l : Multiset (Bool × ℝ)) (s j b : ℕ), l.card = j + b ∧
      2 * s + j + b = r ∧ CentralShape η s j b ∧
      ∀ d : RealFineSupport, d.lines = l → d.HasLines L ∧ d.Counts j b := by
  obtain ⟨s,j,b,hlen,hf,h⟩ := h
  split at h
  · rename_i hp
    obtain ⟨J,Z,S,ν,hJ,hdom,hc,hreal,hpos,hZ,hq,rfl⟩ := h
    let x (i : centralOrdinaryLineIndices (n := r) s) :=
      centralOrdinaryFactorExponent (by omega) hp η hη hlen hf ν i.val
    have hn := (Fintype.card_congr (centralOrdinaryLineEquiv s (by omega) hlen)).symm.trans
      (Fintype.card_fin _)
    refine ⟨Finset.univ.val.map (fun i ↦ (decide (i ∈ S),x i)),s,j,b,?_,hlen,hf,
      fun d he ↦ ⟨hasLines_of_labels d S x he, counts_of_labels d S x he hc hn⟩⟩
    rw [Multiset.card_map,Finset.card_val,Finset.card_univ,hn]
  · rename_i hp
    obtain ⟨S,ν,hdom,hreal,hq,rfl⟩ := h
    let x (i : Fin r) := (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re
    refine ⟨Finset.univ.val.map (fun i ↦ (decide (i ∈ S.val),x i)),s,j,b,?_,hlen,hf,
      fun d he ↦ ⟨hasLines_of_labels d S.val x he, counts_of_labels d S.val x he S.property
        (by rw [Fintype.card_fin]; omega)⟩⟩
    rw [Multiset.card_map,Finset.card_val,Finset.card_univ,Fintype.card_fin]
    omega

private theorem cast_shape {r k : ℕ} {η : Fin r → ℤ} {ν : Fin k → ℤ}
    (e : k = r) (he : ∀ i, ν i = η (Fin.cast e i)) {s j b : ℕ} (h : CentralShape η s j b) :
    CentralShape ν s j b := by
  subst k
  exact (funext he : ν = η).symm ▸ h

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

variable (μ : Fin (Nat.succ m) → ℤ) (hμ : Antitone μ)
    (X : HC.{0} (splitSymplecticPresentation (Nat.succ m)).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (Nat.succ m))) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X).IsIrreducible)
    (hδ : (originalNativeCompactWeightData (Nat.succ m)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X).coaction δ)
    (hw : (originalNativeCompactWeightData (Nat.succ m)).IsHighestWeight δ (originalNativeCompactWeight (Nat.succ m) (fun i ↦ (μ i : ℂ))))

include hμ in
theorem zero_card_centralContentFactor :
    (Finset.univ.filter fun i ↦ signedContent (centralContentFactorWeight μ) i = 0).card =
      (Finset.univ.filter fun i ↦ signedContent μ i = 0).card := by
  let c := centralContentValue ∘ signedContent μ
  let A := contentLevelIndexSet c 0
  have he : (A.filter fun i ↦ signedContent μ i = 0) =
      (Finset.univ.filter fun i ↦ signedContent μ i = 0) := by
    ext i
    simp only [A, contentLevelIndexSet, Finset.mem_filter,Finset.mem_univ,true_and,
      c,Function.comp_apply]
    exact ⟨And.right, fun h ↦ ⟨by norm_num [h,centralContentValue],h⟩⟩
  have hm := congrArg (fun T ↦ (Finset.filter (fun i ↦ signedContent μ i = 0) T).card)
    (Finset.map_orderEmbOfFin_univ A rfl)
  rw [Finset.filter_map,Finset.card_map,he] at hm
  rw [← hm]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,centralContentFactor_signedContent μ hμ]
  <;> rfl

/-- The zero compact entries carry precisely the real line labels of
the chosen ordinary quotient, with their original sign characters. -/
theorem selectedLines_labels (h23 : ABPTV.Theorem23Statement P) (L : OrdinaryLines)
    (hL : SelectedLines μ hμ X δ hX hδ hw h23 L (R := fun k ↦ @NormalLines k)) :
    ∃ (l : Multiset (Bool × ℝ)) (s j b : ℕ),
      l.card = (Finset.univ.filter fun i ↦ signedContent μ i = 0).card ∧
      2 * s + j + b = centralRank μ ∧ CentralShape (centralWeight μ) s j b ∧
      ∀ d : RealFineSupport, d.lines = l → d.HasLines L ∧ d.Counts j b := by
  by_cases hc : centralContentValue ∘ signedContent μ ≠ 0
  · simp only [SelectedLines, dif_pos hc] at hL
    obtain ⟨S,hs⟩ := hL
    obtain ⟨l,s,j,b,hl,hlen,hf,ht⟩ := normalLines_labels hs
    have he := centralContentValue_zero_card μ
    refine ⟨l,s,j,b,?_,hlen.trans he,cast_shape he.symm
      (fun i ↦ by simp [centralContentFactorWeight]) hf,ht⟩
    rw [hl, ← zero_card_centralContentFactor μ hμ]
    exact (central_normal_content_counts (centralContentFactorWeight μ) hlen hf).2.2.symm
  · simp only [SelectedLines, dif_neg hc] at hL
    obtain ⟨l,s,j,b,hl,hlen,hf,ht⟩ := normalLines_labels hL
    have he := not_ne_iff.mp hc
    refine ⟨l,s,j,b,?_,hlen.trans (proposition45_whole_rank μ he).symm,
      cast_shape (proposition45_whole_rank μ he) (proposition45_whole_central μ he) hf,ht⟩
    exact hl.trans (central_normal_content_counts μ hlen hf).2.2.symm

/-- A small absolute content on a chain bounds the centre of every
one of its blocks and hence its actual restored coordinate. -/
theorem fineParameters_chain_bound (h23 : ABPTV.Theorem23Statement P)
    (hU : ∀ (f : Fin n → ℝ) (a : ℝ) (ha : 0 < a), (∃ i, |f i| = a) → ContentLevelUnitaryTheorems f a ha)
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (Nat.succ m)) X) (hH : H.Nondegenerate) (hp : H.PositiveOnFirstNoncompactLevel D)
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hχ : HasInfinitesimalCharacter X.obj.lieAction ((originalLowestPositiveCartan n μ hμ).centralCharacter Λ))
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
  obtain ⟨raw, chain⟩ := proposition43UnitaryInputs_of_classification n μ hμ X δ hX hδ hw h23 hc H hH hU Λ hχ hr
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
  have hbound := contentChain_selected_factor_threshold μ hμ hc X δ hX hδ hw h23 Z I rfl rfl J rfl
    H hH hp Λ hχ hr raw a ha S R gap.nonneg hwidth hgap i rfl
  exact (congrArg Prod.snd he).symm.trans_le (hbound.2 hlt)

end ClassicalFPP.SectionFour
