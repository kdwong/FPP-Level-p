import ClassicalFPP.SectionFourPlateauExterior

/-! The contents of the plateau in Lemma 4.6, on the original dominant weight. -/

noncomputable section
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

def pairContent {n : ℕ} (μ : Fin n → ℤ) (p : ℕ)
    (i : Fin (retainedNegativeCount μ p)) : ℝ :=
  (pairPosition μ p i : ℝ) - (i.val + 1) + (1 + pairParity μ p i) / 2

theorem plateau_profile_eq {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    {p : ℕ} (hp : IsUpperPlateau μ p) :
    centralSites μ + Finset.univ.val.map (fun j : Fin p ↦ centralRank μ + 2 * (j.val + 1)) +
      Finset.univ.val.map (fun i : Fin (retainedNegativeCount μ p) ↦
        centralRank μ + 2 * pairPosition μ p i + pairParity μ p i) + plateauExteriorSites μ p =
      absoluteSites μ := by
  have he : Finset.univ.val.map (fun i : Fin (retainedNegativeCount μ p) ↦
        centralRank μ + 2 * pairPosition μ p i + pairParity μ p i) = plateauNegativeSites μ p := by
    apply congrArg (Multiset.map · Finset.univ.val)
    funext i
    exact (pairPosition_bounds μ hμ p i).2.2.2.symm
  rw [he]
  exact (absoluteSites_plateau_decomposition μ hμ hp).symm

/-- Each retained negative site and its paired positive plateau site have
the same content, with the formula of Lemma 4.6. -/
theorem plateau_pair_contents {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    {p : ℕ} (hp : IsUpperPlateau μ p) (i : Fin (retainedNegativeCount μ p)) :
    splitSymplecticContent (absoluteSites μ) (centralRank μ + 2 * pairPosition μ p i) = pairContent μ p i ∧
      splitSymplecticContent (absoluteSites μ) (retainedNegativeSite μ p i) = pairContent μ p i := by
  have h := splitSymplectic_plateau_pair_contents (n₀ := centralRank μ) (centralSites μ) (plateauExteriorSites μ p)
    (centralSites_card μ) (fun b hb ↦ (centralSites_bound μ hμ hb).trans (Nat.le_add_right _ _))
    (fun b hb ↦ by have := plateauExteriorSites_lower μ hμ hp hb; omega)
    (pairPosition μ p) (pairParity μ p) (pairPosition_strictMono μ hμ p)
    (fun i ↦ (pairPosition_bounds μ hμ p i).1)
    (fun i ↦ (pairPosition_bounds μ hμ p i).2.1)
    (fun i ↦ (pairPosition_bounds μ hμ p i).2.2.1)
  change ∀ i d, d ≤ pairParity μ p i →
    splitSymplecticContent
      (centralSites μ + Finset.univ.val.map (fun j : Fin p ↦ centralRank μ + 2 * (j.val + 1)) +
        Finset.univ.val.map (fun i ↦ centralRank μ + 2 * pairPosition μ p i + pairParity μ p i) +
          plateauExteriorSites μ p) (centralRank μ + 2 * pairPosition μ p i + d) = pairContent μ p i at h
  rw [plateau_profile_eq μ hμ hp] at h
  refine ⟨by simpa only [Nat.add_zero] using h i 0 (Nat.zero_le _), ?_⟩
  rw [(pairPosition_bounds μ hμ p i).2.2.2]
  exact h i (pairParity μ p i) le_rfl

theorem plateau_unmatched_content {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    {p : ℕ} (hp : IsUpperPlateau μ p) (u : ℕ) (hu : 1 ≤ u) (hup : u ≤ p)
    (hun : ∀ i, pairPosition μ p i ≠ u) :
    splitSymplecticContent (absoluteSites μ) (centralRank μ + 2 * u) =
      (u : ℝ) - ((Finset.univ.filter fun i ↦ pairPosition μ p i < u).card : ℝ) := by
  have h := splitSymplectic_plateau_unmatched_content (n₀ := centralRank μ) (centralSites μ) (plateauExteriorSites μ p)
    (centralSites_card μ) (fun b hb ↦ (centralSites_bound μ hμ hb).trans (Nat.le_add_right _ _))
    (fun b hb ↦ by have := plateauExteriorSites_lower μ hμ hp hb; omega)
    (pairPosition μ p) (pairParity μ p) (pairPosition_strictMono μ hμ p)
    (fun i ↦ (pairPosition_bounds μ hμ p i).1)
    (fun i ↦ (pairPosition_bounds μ hμ p i).2.2.1) u hu hup hun
  change splitSymplecticContent
    (centralSites μ + Finset.univ.val.map (fun j : Fin p ↦ centralRank μ + 2 * (j.val + 1)) +
      Finset.univ.val.map (fun i ↦ centralRank μ + 2 * pairPosition μ p i + pairParity μ p i) +
        plateauExteriorSites μ p) _ = _ at h
  rw [plateau_profile_eq μ hμ hp] at h
  exact h

def unmatchedPositions {n : ℕ} (μ : Fin n → ℤ) (p : ℕ) : Finset ℕ :=
  Finset.Icc 1 p \ Finset.univ.image (pairPosition μ p)

/-- In increasing order, the unmatched plateau sites have contents
`1,…,p-q`, where `q` is the actual number of retained negative sites. -/
theorem plateau_unmatched_enumeration {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    {p : ℕ} (hp : IsUpperPlateau μ p) :
    ∃ E : Fin (p - retainedNegativeCount μ p) ≃o ↥(unmatchedPositions μ p),
      ∀ j, splitSymplecticContent (absoluteSites μ) (centralRank μ + 2 * (E j).val) =
        (j.val : ℝ) + 1 := by
  unfold unmatchedPositions
  let R := Finset.univ.image (pairPosition μ p)
  have hR : R ⊆ Finset.Icc 1 p := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_Icc.mpr ⟨(pairPosition_bounds μ hμ p i).1, (pairPosition_bounds μ hμ p i).2.1⟩
  have hcard : R.card = retainedNegativeCount μ p := by
    simp only [R, Finset.card_image_of_injective _ (pairPosition_strictMono μ hμ p).injective,
      Finset.card_univ, Fintype.card_fin]
  have henum := splitSymplectic_plateau_unmatched_enumeration p R hR
  rw [hcard] at henum
  obtain ⟨E, hE⟩ := henum
  refine ⟨E, fun j ↦ ?_⟩
  let u := (E j).val
  have hu : u ∈ Finset.Icc 1 p \ R := (E j).property
  obtain ⟨hu₀, hup⟩ := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hu).1
  have hun : ∀ i, pairPosition μ p i ≠ u := by
    intro i hi
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  change splitSymplecticContent (absoluteSites μ) (centralRank μ + 2 * u) = (j.val : ℝ) + 1
  rw [plateau_unmatched_content μ hμ hp u hu₀ hup hun]
  have heq : R.filter (· < u) = (Finset.univ.filter fun i ↦ pairPosition μ p i < u).image
      (pairPosition μ p) := by
    ext x
    simp only [R, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
  have hc : (R.filter (· < u)).card = (Finset.univ.filter fun i ↦ pairPosition μ p i < u).card := by
    rw [heq, Finset.card_image_of_injective _ (pairPosition_strictMono μ hμ p).injective]
  have hsub : R.filter (· < u) ⊆ Finset.Ico 1 u := by
    intro x hx
    obtain ⟨hxr, hxu⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp (hR hxr)).1, hxu⟩
  have hle : (R.filter (· < u)).card ≤ u := by
    have h := Finset.card_le_card hsub
    rw [Nat.card_Ico] at h
    omega
  have hrank := congrArg (fun a : ℕ ↦ (a : ℝ)) (hE j)
  change ((u - (R.filter (· < u)).card : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) at hrank
  rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one, hc] at hrank
  exact hrank

theorem pairContent_ge_half {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ) (p : ℕ)
    (i : Fin (retainedNegativeCount μ p)) : 1 / 2 ≤ pairContent μ p i := by
  have hr := pairPosition_strictMono μ hμ p
  have hsub : (Finset.Iic i).image (pairPosition μ p) ⊆ Finset.Icc 1 (pairPosition μ p i) := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_Icc.mpr ⟨(pairPosition_bounds μ hμ p j).1, hr.monotone (Finset.mem_Iic.mp hj)⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hr.injective, Fin.card_Iic, Nat.card_Icc] at h
  have h' : (i.val : ℝ) + 1 ≤ pairPosition μ p i := by exact_mod_cast (show i.val + 1 ≤ pairPosition μ p i by omega)
  have he := Nat.cast_nonneg (α := ℝ) (pairParity μ p i)
  unfold pairContent
  linarith

/-- At the first excluded site, all paired contents and the largest
unmatched content are strictly smaller. The endpoint hypotheses are
deduced from the original dominant weight. -/
theorem plateau_first_exterior_gap {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    {p b : ℕ} (hp : IsUpperPlateau μ p) (hb : b ∈ plateauExteriorSites μ p)
    (hmin : ∀ d ∈ plateauExteriorSites μ p, b ≤ d) :
    (∀ i, pairContent μ p i < splitSymplecticContent (absoluteSites μ) b) ∧
      (p : ℝ) - retainedNegativeCount μ p < splitSymplecticContent (absoluteSites μ) b := by
  have h := splitSymplectic_plateau_first_exterior_gap (n₀ := centralRank μ) (centralSites μ) (plateauExteriorSites μ p)
    (centralSites_card μ) (fun d hd ↦ (centralSites_bound μ hμ hd).trans (Nat.le_add_right _ _))
    hmin (plateauExteriorSites_lower μ hμ hp hb) (pairPosition μ p) (pairParity μ p)
    (pairPosition_strictMono μ hμ p) (fun i ↦ (pairPosition_bounds μ hμ p i).2.1)
    (fun i ↦ (pairPosition_bounds μ hμ p i).2.2.1) (plateauExteriorSites_count_le_two μ hμ hp b)
    (by
      intro he
      have hb' : centralRank μ + 2 * p + 2 ∈ plateauExteriorSites μ p := he ▸ hb
      have hn := plateauExteriorSites_near_boundary μ hμ hp hb'
      refine ⟨by simpa only [he] using hn.1, fun i ↦ ?_⟩
      have hs := hn.2 i
      rw [(pairPosition_bounds μ hμ p i).2.2.2] at hs
      simpa only [he] using hs)
  change (∀ i, pairContent μ p i < splitSymplecticContent
    (centralSites μ + Finset.univ.val.map (fun j : Fin p ↦ centralRank μ + 2 * (j.val + 1)) +
      Finset.univ.val.map (fun i ↦ centralRank μ + 2 * pairPosition μ p i + pairParity μ p i) +
        plateauExteriorSites μ p) b) ∧ _ at h
  rw [plateau_profile_eq μ hμ hp] at h
  exact h

theorem plateau_exterior_gap {n : ℕ} (μ : Fin n → ℤ) (hμ : Antitone μ)
    {p b : ℕ} (hp : IsUpperPlateau μ p) (hb : b ∈ plateauExteriorSites μ p) :
    (∀ i, pairContent μ p i < splitSymplecticContent (absoluteSites μ) b) ∧
      (p : ℝ) - retainedNegativeCount μ p < splitSymplecticContent (absoluteSites μ) b := by
  let S := (plateauExteriorSites μ p).toFinset
  have hS : S.Nonempty := ⟨b, Multiset.mem_toFinset.mpr hb⟩
  let a := S.min' hS
  have ha : a ∈ plateauExteriorSites μ p := Multiset.mem_toFinset.mp (Finset.min'_mem S hS)
  have hmin (d) (hd : d ∈ plateauExteriorSites μ p) : a ≤ d :=
    Finset.min'_le S d (Multiset.mem_toFinset.mpr hd)
  obtain ⟨hpairs, hm⟩ := plateau_first_exterior_gap μ hμ hp ha hmin
  have haa : a ∈ absoluteSites μ := by
    rw [absoluteSites_plateau_decomposition μ hμ hp]
    exact Multiset.mem_add.mpr (Or.inr ha)
  have hba : b ∈ absoluteSites μ := by
    rw [absoluteSites_plateau_decomposition μ hμ hp]
    exact Multiset.mem_add.mpr (Or.inr hb)
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp haa
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hba
  have hmono : splitSymplecticContent (absoluteSites μ) a ≤ splitSymplecticContent (absoluteSites μ) b := by
    rw [← hi, ← hj]
    exact absoluteContent_monotone μ hμ i j (by rw [hi, hj]; exact hmin b hb)
  exact ⟨fun i ↦ (hpairs i).trans_le hmono, hm.trans_le hmono⟩

end ClassicalFPP.SectionFour
