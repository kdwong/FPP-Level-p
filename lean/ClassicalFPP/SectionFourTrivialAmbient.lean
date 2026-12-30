import AlgebraicFPP.HCBottomLayerApplications
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourPlateauSelection
import ClassicalFPP.SectionFourTransfer
import ClassicalFPP.SectionFourSignAmbient
import ClassicalFPP.SectionFourOriginalCompactTypes
import ClassicalFPP.BottomLayerApplications

/-! Restoration of the exterior coordinates in Proposition 4.10. -/

open Langlands.HarishChandra

namespace ClassicalFPP.SectionFour

open scoped BigOperators

/-- The retained coordinates form the interval consisting of the upper
plateau, the original central interval, and the retained negative sites. -/
noncomputable def plateauInterval {n : ℕ} (μ : Fin n → ℤ) {p : ℕ} (hp : IsUpperPlateau μ p) :
    Fin (p + centralRank μ + retainedNegativeCount μ p) ↪ Fin n :=
  ⟨fun i ↦ ⟨(positiveIndices μ).card - p + i.val, by
      have := i.isLt
      have hp' := hp.1
      have hq := retainedNegativeCount_le μ p
      have hPQ := exterior_counts_le μ
      unfold centralRank at *
      omega⟩,
    fun i j h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

/-- At a retained negative site the restored coordinate is
`κ₀ + 1 - (2(r-i)+2+ε)` with index `i` counted from one. -/
theorem plateau_retained_negative_weight {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (p : ℕ)
    (i : Fin (retainedNegativeCount μ p)) :
    μ (negativeIndex μ (retainedNegativeIndex μ p i)) =
      ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card + 1 -
        (2 * ((pairPosition μ p i : ℤ) - (i.val + 1)) + 2 + pairParity μ p i) := by
  let j := retainedNegativeIndex μ p i
  have hs : site μ (negativeIndex μ j) < 0 := negativeIndex_site_neg μ hμ j
  have habs : (retainedNegativeSite μ p i : ℤ) = -site μ (negativeIndex μ j) := by
    change ((site μ (negativeIndex μ j)).natAbs : ℤ) = _
    omega
  have he := congrArg (fun x : ℕ ↦ (x : ℤ)) (pairPosition_bounds μ hμ p i).2.2.2
  push_cast at he
  rw [habs] at he
  change -(μ (negativeIndex μ j) + (n : ℤ) - 1 - 2 * (negativeIndex μ j).val) = _ at he
  have hPQ := exterior_counts_le μ
  simp only [negativeIndex, j, retainedNegativeIndex] at he ⊢
  unfold centralRank at he
  omega

/-- The upper plateau gives the constant normalized coordinate `m+1`,
where `m` is the number of unmatched positive sites. -/
theorem plateau_normalized_weight_upper {n p : ℕ} (μ : Fin n → ℤ) (hp : IsUpperPlateau μ p)
    (i : Fin (p + centralRank μ + retainedNegativeCount μ p)) (hi : i.val < p) :
    μ (plateauInterval μ hp i) - (((positiveIndices μ).card : ℤ) -
      (negativeIndices μ).card - (p - retainedNegativeCount μ p : ℕ)) =
        (p - retainedNegativeCount μ p : ℕ) + 1 := by
  have h := hp.2.1 (plateauInterval μ hp i)
  have he : (plateauInterval μ hp i).val = (positiveIndices μ).card - p + i.val := rfl
  have hp₀ := hp.1
  rw [h (by omega) (by omega)]
  ring

/-- On the original central interval the normalized coordinates are its
central weight with the constant `m` added. -/
theorem plateau_normalized_weight_central {n p : ℕ} (μ : Fin n → ℤ) (hp : IsUpperPlateau μ p)
    (i : Fin (centralRank μ)) :
    μ (plateauInterval μ hp ⟨p + i.val, by have := i.isLt; omega⟩) -
      (((positiveIndices μ).card : ℤ) - (negativeIndices μ).card - (p - retainedNegativeCount μ p : ℕ)) =
        centralWeight μ i + (p - retainedNegativeCount μ p : ℕ) := by
  have he : plateauInterval μ hp ⟨p + i.val, by have := i.isLt; omega⟩ = centralIndex μ i := by
    apply Fin.ext
    change (positiveIndices μ).card - p + (p + i.val) = (positiveIndices μ).card + i.val
    have := hp.1
    omega
  rw [he]
  unfold centralWeight
  ring

/-- On the paired negative sites the normalized coordinate is `A-k`,
where `A=m+1` and `k` is the degree of the corresponding plane. -/
theorem plateau_normalized_weight_negative {n p : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hp : IsUpperPlateau μ p) (i : Fin (retainedNegativeCount μ p)) :
    μ (plateauInterval μ hp ⟨p + centralRank μ + i.val, by have := i.isLt; omega⟩) -
      (((positiveIndices μ).card : ℤ) - (negativeIndices μ).card - (p - retainedNegativeCount μ p : ℕ)) =
      (p - retainedNegativeCount μ p : ℕ) + 1 -
        (2 * ((pairPosition μ p i : ℤ) - (i.val + 1)) + 2 + pairParity μ p i) := by
  have he : plateauInterval μ hp ⟨p + centralRank μ + i.val, by have := i.isLt; omega⟩ =
      negativeIndex μ (retainedNegativeIndex μ p i) := by
    apply Fin.ext
    change (positiveIndices μ).card - p + (p + centralRank μ + i.val) =
      n - (negativeIndices μ).card + i.val
    have := hp.1
    have := exterior_counts_le μ
    unfold centralRank
    omega
  rw [he, plateau_retained_negative_weight μ hμ p i]
  ring

/-- The two boxes of a horizontal strip either lie in one row or lie in
two rows with strictly decreasing original lengths. -/
theorem horizontalTwoStrip_eq_raisedPair {n : ℕ} {μ ν : Fin n → ℤ}
    (h : IsHorizontalTwoStrip μ ν) :
    ∃ i j, i ≤ j ∧ (i < j → μ j < μ i) ∧ ν = raisedPair μ i j := by
  classical
  let d (a : Fin n) := ν a - μ a
  have hd (a : Fin n) : 0 ≤ d a := sub_nonneg.mpr (h.2.2.1 a)
  have hs : ∑ a, d a = 2 := h.2.2.2.1
  have hle (a : Fin n) : d a ≤ 2 := hs ▸ Finset.single_le_sum (fun b _ ↦ hd b) (Finset.mem_univ a)
  by_cases hdouble : ∃ i, d i = 2
  · obtain ⟨i, hi⟩ := hdouble
    have hz : ∑ a ∈ Finset.univ.erase i, d a = 0 := by
      have he := Finset.sum_erase_add Finset.univ d (Finset.mem_univ i)
      rw [hs, hi] at he
      omega
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ hd a)).mp hz
    refine ⟨i, i, le_rfl, fun hi ↦ (lt_irrefl _ hi).elim, ?_⟩
    funext a
    by_cases ha : a = i
    · subst a
      simp only [raisedPair, if_true]
      dsimp only [d] at hi
      omega
    · have hz := hzero a (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩)
      simp only [raisedPair, ha, if_false, add_zero]
      dsimp only [d] at hz
      omega
  · let S := Finset.univ.filter (fun a ↦ d a = 1)
    have h01 (a : Fin n) : d a = if a ∈ S then 1 else 0 := by
      have h₂ : d a ≠ 2 := fun ha ↦ hdouble ⟨a, ha⟩
      have := hd a
      have := hle a
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    have hcard : S.card = 2 := by
      simp_rw [h01] at hs
      rw [← Finset.sum_filter] at hs
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at hs
      exact_mod_cast hs
    obtain ⟨i, j, hij, hS⟩ := Finset.card_eq_two.mp hcard
    have he (a : Fin n) : ν a = raisedPair μ i j a := by
      have ha := h01 a
      rw [hS] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      dsimp only [d] at ha
      dsimp only [raisedPair]
      split_ifs at ha ⊢ <;> omega
    have hstrict (a b : Fin n) (hab : a < b) (hb : b ∈ S) : μ b < μ a := by
      have h₁ := h01 b
      rw [if_pos hb] at h₁
      have h₂ := h.2.2.2.2 a b hab
      dsimp only [d] at h₁
      omega
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨i, j, hlt.le, fun hlt ↦ hstrict i j hlt (by rw [hS]; simp), funext he⟩
    · refine ⟨j, i, hlt.le, fun hlt ↦ hstrict j i hlt (by rw [hS]; simp), ?_⟩
      funext a
      rw [he]
      simp only [raisedPair]
      ac_rfl

/-- Restore the determinant shift on the interval of coordinates retained in
the plateau construction, keeping the exterior coordinates fixed. The upper
boundary bound and the horizontal strip on the interval imply the ambient
horizontal strip. -/
theorem plateau_restore_horizontalTwoStrip {n N p : ℕ} (μ : Fin n → ℤ)
    (hμ : Antitone μ) (hp : IsUpperPlateau μ p)
    (η τ : Fin N → ℤ) (hstrip : IsHorizontalTwoStrip η τ)
    (hcap : ∀ i, τ i ≤ (p - retainedNegativeCount μ p : ℕ) + 2)
    (hlen : (positiveIndices μ).card - p + N ≤ n)
    (hη : ∀ i : Fin N, μ ⟨(positiveIndices μ).card - p + i.val, by
        have := i.isLt; omega⟩ = η i +
        (((positiveIndices μ).card : ℤ) - (negativeIndices μ).card -
          (p - retainedNegativeCount μ p : ℕ))) :
    ∃ ν : Fin n → ℤ, IsHorizontalTwoStrip μ ν ∧
      (∀ i : Fin N, ν ⟨(positiveIndices μ).card - p + i.val, by
        have := i.isLt; omega⟩ - μ ⟨(positiveIndices μ).card - p + i.val, by
        have := i.isLt; omega⟩ = τ i - η i) ∧
      ∀ a, a.val < (positiveIndices μ).card - p ∨
        (positiveIndices μ).card - p + N ≤ a.val → ν a = μ a := by
  classical
  set L := (positiveIndices μ).card - p with hL
  let s : ℤ := ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card -
    (p - retainedNegativeCount μ p : ℕ)
  let e : Fin N ↪ Fin n :=
    ⟨fun i ↦ ⟨L + i.val, by have := i.isLt; omega⟩, fun i j h ↦
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let ν (a : Fin n) : ℤ :=
    if h : L ≤ a.val ∧ a.val < L + N then τ ⟨a.val - L, by omega⟩ + s else μ a
  have he (i : Fin N) : ν (e i) = τ i + s := by
    unfold ν
    have hi : (e i).val = L + i.val := rfl
    rw [dif_pos (by have := i.isLt; omega)]
    congr 2
    exact Fin.ext (show (e i).val - L = i.val by omega)
  have ho (a : Fin n) (h : a.val < L ∨ L + N ≤ a.val) : ν a = μ a :=
    dif_neg (by omega)
  have hm (a : Fin n) (h : L ≤ a.val ∧ a.val < L + N) :
      ∃ i : Fin N, e i = a :=
    ⟨⟨a.val - L, by omega⟩, Fin.ext (show L + (a.val - L) = a.val by omega)⟩
  have hinc (a : Fin n) : μ a ≤ ν a := by
    by_cases h : L ≤ a.val ∧ a.val < L + N
    · obtain ⟨i, rfl⟩ := hm a h
      rw [he, show μ (e i) = η i + s from hη i]
      exact add_le_add_left (hstrip.2.2.1 i) s
    · rw [ho a (by omega)]
  have hinter (a b : Fin n) (hab : a < b) : ν b ≤ μ a := by
    by_cases hb : L ≤ b.val ∧ b.val < L + N
    · obtain ⟨j, rfl⟩ := hm b hb
      have haj : a.val < L + j.val := hab
      by_cases ha : a.val < L
      · have hu := hp.2.2 a ha
        have ht := hcap j
        rw [he]
        dsimp only [s]
        omega
      · obtain ⟨i, rfl⟩ := hm a (by omega)
        have hij : i < j := by change L + i.val < L + j.val at haj; omega
        rw [he, show μ (e i) = η i + s from hη i]
        exact add_le_add_left (hstrip.2.2.2.2 i j hij) s
    · rw [ho b (by omega)]
      exact hμ hab.le
  refine ⟨ν, ⟨hμ, ?_, hinc, ?_, hinter⟩, ?_, ho⟩
  · intro i j hij
    rcases lt_or_eq_of_le hij with h | rfl
    · exact (hinter i j h).trans (hinc i)
    · rfl
  · calc
      (∑ a, (ν a - μ a)) = ∑ a ∈ Finset.univ.map e, (ν a - μ a) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro a _ ha
        have h : ¬ (L ≤ a.val ∧ a.val < L + N) := by
          intro h
          obtain ⟨i, rfl⟩ := hm a h
          exact ha (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        rw [ho a (by omega), sub_self]
      _ = ∑ i, (τ i - η i) := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro i _
        rw [he, show μ (e i) = η i + s from hη i]
        exact add_sub_add_right_eq_sub _ _ _
      _ = 2 := hstrip.2.2.2.1
  · intro i
    change ν (e i) - μ (e i) = _
    rw [he, show μ (e i) = η i + s from hη i]
    exact add_sub_add_right_eq_sub _ _ _

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

/-- The restored horizontal strip gives an actual upper first-level
neighbour of the ambient compact type. -/
theorem original_horizontalTwoStrip_neighbor {n : ℕ}
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    {μ ν : Fin (n + 1) → ℤ} (h : IsHorizontalTwoStrip μ ν)
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun a ↦ (μ a : ℂ))))
    (hτ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight τ
      (originalNativeCompactWeight (n + 1) (fun a ↦ (ν a : ℂ)))) :
    (originalNativeCompactWeightData (n + 1)).IsNeighbor δ τ := by
  obtain ⟨i, j, hij, hstrict, rfl⟩ := horizontalTwoStrip_eq_raisedPair h
  rcases lt_or_eq_of_le hij with hlt | rfl
  · exact original_raisedPair_neighbor_unconditional δ τ μ h.1 i j hlt (hstrict hlt) h.2.1 hδ hτ
  · exact original_raisedSameRow_neighbor δ τ μ h.1 i h.2.1 hδ hτ

/-- Under the bottom-layer comparison of Theorem 2.3, opposite signs on
the lowest and detecting Levi types yield ambient indefiniteness. The
ambient type is furnished by Theorem 2.3 and its first-level occurrence
follows from the restored horizontal strip. -/
theorem trivialLine_first_level_of_selected_signs {n : ℕ}
    {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    {Q : ProperThetaStableParabolic (originalSymplecticCartanPair (n + 1)) B}
    {C : BottomLayerCartan (originalNativeCompactWeightData (n + 1)) Q}
    {X : HC.{0} (splitSymplecticPresentation (n + 1)).pair}
    (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (n + 1)))
    {μ ν : Fin (n + 1) → ℤ} (hstrip : IsHorizontalTwoStrip μ ν)
    (hμ : I.weight = originalNativeCompactWeight (n + 1) (fun a ↦ (μ a : ℂ)))
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate)
    (b : (I.selectedLevi h23).LeviForm) (hb : b.toForm.Nondegenerate)
    (σ : LeviCompactType B) (hσ : σ.Occurs (I.selectedLevi h23).inducing.coaction)
    (hσweight : C.IsLeviHighestWeight σ ((I.selectedLevi h23).lowestWeight +
      Sub.sub (α := C.Weight) (originalNativeCompactWeight (n + 1) (fun a ↦ (ν a : ℂ))) I.weight))
    (u : (I.selectedLevi h23).lowestType.isotypic (I.selectedLevi h23).inducing.coaction)
    (v : σ.isotypic (I.selectedLevi h23).inducing.coaction)
    (hopposite : (b.toForm u u).re * (b.toForm v v).re < 0) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (n + 1)) (originalNativeCompactWeightData (n + 1)) X) := by
  let w : C.Weight := originalNativeCompactWeight (n + 1) (fun a ↦ (ν a : ℂ))
  let Δ := Sub.sub (α := C.Weight) w I.weight
  have hΔ : I.weight + Δ = w := (add_comm _ _).trans (sub_add_cancel w I.weight)
  have hdom : C.compactDominant (I.weight + Δ) := by
    rw [hΔ]
    exact originalCompactDominant_of_antitone_anyParabolic (n + 1) C ν hstrip.2.1
  obtain ⟨_, _, comparison⟩ := I.selectedLevi_signatures h23 H b hH hb
  obtain ⟨τ, hτ, _⟩ := (comparison σ Δ hσ hσweight hdom).1
  have hτ' : (originalNativeCompactWeightData (n + 1)).IsHighestWeight τ w := hΔ ▸ hτ
  exact I.first_level_indefinite h23 H hH b hb σ τ Δ hσ hσweight hdom hτ
    (original_horizontalTwoStrip_neighbor I.lowestType τ hstrip (hμ ▸ I.highest) hτ') u v hopposite

end ClassicalFPP.SectionFour
