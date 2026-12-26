import ClassicalFPP.ExternalSymplecticParameters
import ClassicalFPP.SectionFourPlateauContentChain
import ClassicalFPP.SectionFourPlateauSelectedLowest
import ClassicalFPP.SectionFourCentralContents
import Batteries.Tactic.OpenPrivate

/-! The discrete parameters on the retained interval of Lemma 4.6. -/

noncomputable section

namespace ClassicalFPP.SectionFour

open EnlargedCompactWeight
open private plateauOrder prependFin prependFin_val_left prependFin_val_right
  from ClassicalFPP.SectionFourPlateauWeight
open private plateau_signedContent_site from ClassicalFPP.SectionFourPlateauContentChain

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {n p s j b : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (hp : IsUpperPlateau μ p)

local notation "q" => retainedNegativeCount μ p
local notation "m" => p - q
local notation "N" => p + centralRank μ + q

include hμ hp in
private theorem plateauPositiveOrder :
    ∃ e : Fin (m) ⊕ Fin (q) ≃ Fin p,
      (∀ i, signedContent μ (plateauInterval μ hp ((e (.inl i)).castAdd (centralRank μ + q) |>.cast
        (Nat.add_assoc p (centralRank μ) q).symm)) = (i.val : ℝ) + 1) ∧
      (∀ i, signedContent μ (plateauInterval μ hp ((e (.inr i)).castAdd (centralRank μ + q) |>.cast
        (Nat.add_assoc p (centralRank μ) q).symm)) = pairContent μ p i) := by
  obtain ⟨E, hE⟩ := plateau_unmatched_enumeration μ hμ hp
  let u : Fin (m) ⊕ Fin (q) → ℕ := Sum.elim (fun i ↦ (E i).val) (pairPosition μ p)
  have bound (i) : 1 ≤ u i ∧ u i ≤ p := by
    rcases i with i | i
    · exact Finset.mem_Icc.mp (Finset.mem_sdiff.mp (E i).property).1
    · exact ⟨(pairPosition_bounds μ hμ p i).1, (pairPosition_bounds μ hμ p i).2.1⟩
  have disj (i : Fin (m)) (k : Fin (q)) : (E i).val ≠ pairPosition μ p k :=
    fun h ↦ (Finset.mem_sdiff.mp (E i).property).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h.symm⟩)
  have inj : Function.Injective u := by
    rintro (i | i) (k | k) h
    · exact congrArg Sum.inl (E.injective (Subtype.ext h))
    · exact (disj i k h).elim
    · exact (disj k i h.symm).elim
    · exact congrArg Sum.inr ((pairPosition_strictMono μ hμ p).injective h)
  let f := fun i ↦ (⟨p - u i, by have := bound i; omega⟩ : Fin p)
  have hq := retainedNegativeCount_le_plateau μ hμ p
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro i k h
    have := congrArg Fin.val h
    change p - u i = p - u k at this
    have := bound i
    have := bound k
    exact inj (by omega), by simp [Nat.sub_add_cancel hq]⟩)
  have h (i) : signedContent μ (plateauInterval μ hp ((e i).castAdd (centralRank μ + q) |>.cast
      (Nat.add_assoc p (centralRank μ) q).symm)) =
        splitSymplecticContent (absoluteSites μ) (centralRank μ + 2 * u i) := by
    let z : Fin p := ⟨u i - 1, by have := bound i; omega⟩
    have hi : plateauInterval μ hp ((e i).castAdd (centralRank μ + q) |>.cast
        (Nat.add_assoc p (centralRank μ) q).symm) = plateauIndex μ hp.1 z := by
      apply Fin.ext
      change (positiveIndices μ).card - p + (p - u i) = (positiveIndices μ).card - (u i - 1 + 1)
      have := bound i
      have := hp.1
      omega
    rw [hi, ← show z.val + 1 = u i by dsimp only [z]; have := bound i; omega]
    exact plateau_signedContent_site μ hp z
  exact ⟨e, fun i ↦ (h (.inl i)).trans (hE i), fun i ↦ (h (.inr i)).trans
    (plateau_pair_contents μ hμ hp i).1⟩

include hμ hp in
/-- Each original plane contributes a pair of half-integers of absolute
value one half. Each matched pair contributes the discrete parameter
of degree twice its common absolute content plus one. The remaining
positive entries are precisely the holomorphic string. -/
theorem plateau_restricted_profile (a : ℝ)
    (hcut : ∀ i, plateauCutValue a (signedContent μ i) = 0 ↔
      (site μ i).natAbs ≤ centralRank μ + 2 * p + 1)
    (hlen : 2 * s + j + b = centralRank μ)
    (hform : ∀ i : Fin (centralRank μ), centralWeight μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1) :
    (Finset.univ.val.map (signedContent μ)).filter (fun t ↦ plateauCutValue a t = 0) =
      splitCompactProfile (m) j b (enlargedPlaneDegrees μ p s) := by
  obtain ⟨u, hu, hv⟩ := plateauPositiveOrder μ hμ hp
  have hc : s + (j + (b + (s + q))) = centralRank μ + q := by omega
  let v : (Fin s ⊕ Fin j ⊕ Fin b ⊕ Fin s ⊕ Fin (q)) ≃ Fin (centralRank μ + q) :=
    (prependFin (prependFin (prependFin finSumFinEquiv))).trans (finCongr hc)
  let e : Coordinates (s + q) j b (m) ≃ Fin (N) :=
    (plateauOrder (m) (q) s j b).trans ((Equiv.sumAssoc _ _ _).symm.trans
      ((Equiv.sumCongr u v).trans (finSumFinEquiv.trans (finCongr (Nat.add_assoc _ _ _).symm))))
  let f (i) := signedContent μ (plateauInterval μ hp (e i))
  have center (x) (i : Fin (centralRank μ)) (hi : (e x).val = p + i.val) :
      f x = if i.val < s then 1 / 2 else if i.val < centralRank μ - s then 0 else -1 / 2 := by
    have he : plateauInterval μ hp (e x) = centralIndex μ i := by
      apply Fin.ext
      change (positiveIndices μ).card - p + (e x).val = (positiveIndices μ).card + i.val
      have := hp.1
      omega
    unfold f
    rw [he, ← centralWeight_signedContent μ hμ, central_normal_signedContent _ hlen hform]
  have neg (x) (i : Fin (q)) (hi : (e x).val = p + centralRank μ + i.val) :
      f x = -pairContent μ p i := by
    have he : plateauInterval μ hp (e x) = negativeIndex μ (retainedNegativeIndex μ p i) := by
      apply Fin.ext
      change (positiveIndices μ).card - p + (e x).val = n - (negativeIndices μ).card + i.val
      have := hp.1
      have := exterior_counts_le μ
      unfold centralRank at hi
      omega
    unfold f
    rw [he, signedContent_of_nonpos μ _ (negativeIndex_site_neg μ hμ _).le]
    exact congrArg Neg.neg (plateau_pair_contents μ hμ hp i).2
  rw [Multiset.filter_map]
  change (contentLevelIndexSet (plateauCutValue a ∘ signedContent μ) 0).val.map _ = _
  rw [plateauCut_zero_axes μ hμ hp a hcut, Finset.map_val, Multiset.map_map,
    ← Multiset.map_univ_val_equiv e, Multiset.map_map, splitCompactProfile]
  apply congrArg (Multiset.map · Finset.univ.val)
  funext x
  change f x = _
  rcases x with (x | x) | ((x | x) | x)
  · obtain ⟨x | x, rfl⟩ := (finSumFinEquiv («m» := s) (n := q)).surjective x
    · rw [center _ ⟨x.val, by omega⟩ (by
        simp [e, plateauOrder, v, prependFin_val_left, finSumFinEquiv_apply_right])]
      norm_num [x.isLt, enlargedPlaneDegrees]
    · simp only [enlargedPlaneDegrees, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
        plateauPlaneDegree_eq μ hμ]
      convert hv x using 1
      · simp [f, e, plateauOrder, finSumFinEquiv_apply_left]
      · ring
  · obtain ⟨x | x, rfl⟩ := (finSumFinEquiv («m» := s) (n := q)).surjective x
    · rw [center _ ⟨s + j + b + x.val, by omega⟩ (by
        simp [e, plateauOrder, v, prependFin_val_right, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right]; omega)]
      rw [if_neg (by dsimp; omega), if_neg (by dsimp; omega)]
      norm_num [enlargedPlaneDegrees]
    · rw [neg _ x (by simp [e, plateauOrder, v, prependFin_val_right, finSumFinEquiv_apply_right]; omega)]
      simp only [enlargedPlaneDegrees, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr,
        plateauPlaneDegree_eq μ hμ]
      ring
  · rw [center _ ⟨s + x.val, by omega⟩ (by
      simp [e, plateauOrder, v, prependFin_val_right, prependFin_val_left, finSumFinEquiv_apply_right])]
    rw [if_neg (by dsimp; omega), if_pos (by dsimp; omega)]
  · rw [center _ ⟨s + j + x.val, by omega⟩ (by
      simp [e, plateauOrder, v, prependFin_val_right, prependFin_val_left, finSumFinEquiv_apply_right]; omega)]
    rw [if_neg (by dsimp; omega), if_pos (by dsimp; omega)]
  · simpa [f, e, plateauOrder, finSumFinEquiv_apply_left] using hu x

end ClassicalFPP.SectionFour
