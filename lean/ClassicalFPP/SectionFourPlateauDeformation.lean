import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourProposition410Proof
import ClassicalFPP.SectionFourFineCoordinates
import ClassicalFPP.SectionFourProposition45Transfer

/-! Proposition 4.10 on the actual retained symplectic factor. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation lemma47SplitStandardModule

def RealFineSupport.AtGap (d : RealFineSupport) (ℓ h : ℝ) : Prop :=
  ∃ L : OrdinaryLines, d.HasLines L ∧ (∀ i, 0 ≤ L.x i ∧ (L.x i ≤ ℓ ∨ h ≤ L.x i)) ∧
    ¬ L.SignMoves h ∧ ∃ i, h ≤ L.x i

theorem fineLines_at_gap (d : RealFineSupport) (L : OrdinaryLines)
    {s : Set ℝ} {ℓ h : ℝ} (gap : AbsoluteSpectralGap s ℓ h)
    (hl : ∀ z ∈ d.lines, 0 ≤ z.2 ∧ z.2 ∈ s)
    (he : d.HasLines L) (hs : ¬ L.SignMoves h) (hm : ∃ i, h ≤ L.x i) :
    d.AtGap ℓ h := by
  refine ⟨L, he, fun i ↦ ?_, hs, hm⟩
  obtain ⟨I, hI⟩ := he
  rw [hI] at hl
  have hi := hl _ (Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ i)))
  exact ⟨hi.1, gap.separates _ hi.2⟩

theorem RealFineSupport.AtGap.nonempty {d : RealFineSupport} {ℓ h : ℝ} (h₀ : d.AtGap ℓ h) :
    0 < d.lines.card := by
  obtain ⟨L, ⟨I, he⟩, _, _, i, _⟩ := h₀
  rw [he, Multiset.card_map, Finset.card_val, Finset.card_univ]
  exact Fintype.card_pos_iff.mpr ⟨i⟩

/-- Match the indices before the character shift, also for repeated exponents. -/
theorem RealFineSupport.HasLines.matching {d : RealFineSupport} {L : OrdinaryLines}
    (tags : d.HasLines L) {j b : ℕ} (y : Fin j ⊕ Fin b → ℝ)
    (labels : d.lines = Finset.univ.val.map (fun i ↦ (i.isLeft, y i))) :
    ∃ e : Fin j ⊕ Fin b ≃ L.ι, ∀ i, (e i ∈ L.sign ↔ i.isLeft = true) ∧ L.x (e i) = y i := by
  obtain ⟨I, hi⟩ := tags
  let f (i : Fin j ⊕ Fin b) := (i.isLeft, y i)
  let g (i : L.ι) := (decide (i ∈ L.sign), L.x i)
  have he : Finset.univ.val.map f = Finset.univ.val.map g := labels.symm.trans hi
  have hc (a : Bool × ℝ) :
      Fintype.card {i // f i = a} = Fintype.card {i // g i = a} := by
    have hk := congrArg (fun s : Multiset (Bool × ℝ) ↦ (s.filter (· = a)).card) he
    simpa only [Fintype.card_subtype, Finset.card, Finset.filter_val, Multiset.filter_map,
      Multiset.card_map, Function.comp_def] using hk
  let E a := Fintype.equivOfCardEq (hc a)
  refine ⟨Equiv.ofFiberEquiv E, fun i ↦ ?_⟩
  have hx := Equiv.ofFiberEquiv_map E i
  exact ⟨by simpa [g, f] using iff_of_eq (congrArg (fun x ↦ x.1 = true) hx), congrArg Prod.snd hx⟩

open Representations EnlargedCompactWeight
local notation "G[" r "]" => (originalSymplecticCartanPair r).pairCoordinates

variable {n p r m R j b : ℕ}

local notation "J" => Lemma47SplitBlock R j b
local notation "line" i => (Sum.inr (Sum.inr i) : J)

/-- Residual signs and the change of highest weight in the original
coordinates, before tensoring with the exterior representation. -/
def RetainedSigns (Y : Representations.{0} G[r]) (δ : CompactType (compactSymplecticCoordinateAlgebra r))
    (η : Fin r → ℤ) (μ : Fin n → ℤ) (p : ℕ) (hlen : (positiveIndices μ).card - p + r ≤ n) : Prop :=
  ∃ (γ : CompactType (compactSymplecticCoordinateAlgebra r)) (τ : Fin r → ℤ) (ν : Fin n → ℤ),
    (originalNativeCompactWeightData r).IsHighestWeight γ (originalNativeCompactWeight r (fun i ↦ (τ i : ℂ))) ∧
    IsHorizontalTwoStrip η τ ∧ IsHorizontalTwoStrip μ ν ∧
    (∀ i : Fin r, ν ⟨(positiveIndices μ).card - p + i.val, by omega⟩ -
      μ ⟨(positiveIndices μ).card - p + i.val, by omega⟩ = τ i - η i) ∧
    (∀ i, i.val < (positiveIndices μ).card - p ∨ (positiveIndices μ).card - p + r ≤ i.val →
      ν i = μ i) ∧ MovingSignResidualSigns Y δ γ

set_option maxHeartbeats 4350000 in
private theorem prescribed_quotient_of_plateau_parameters
    {paramRel : SymplecticParameterRelation}
    (hord : OrdinaryCorrespondenceStatement paramRel scalarDiscreteParameter)
    (Y : Representations.{0} G[r]) (D : RealFineSupport) (hd : paramRel r Y D)
    (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin r)
    (S : Finset (Fin b)) (t : J → ℂ) (k : Fin R → ℕ) (hk : ∀ i, 2 ≤ k i)
    (H : Representations.{0} G[m])
    (hDisc : HasDiscreteParameter scalarDiscreteParameter m H D.single)
    (ht : ∀ i, conj (t i) = t i) (hnn : ∀ i, 0 ≤ (t i).re)
    (hplanes : D.planes = Finset.univ.val.map
      (fun i ↦ (((k i : ℝ) - 1) / 2, (t (.inl i)).re)))
    (htwist : D.lines.map (fun l ↦ (D.lineShift * (-1 : ℂ) ^ l.1.toNat, l.2)) =
      Finset.univ.val.map (fun i : Fin j ⊕ Fin b ↦
        ((-1 : ℂ) ^ Sum.elim (fun _ ↦ m + 1) (fun _ ↦ m + 1 - 1) i, (t (.inr i)).re))) :
    OrdinaryInduction.ComparisonData.IsPrescribedQuotient Y (orderedPlateauStandard e S t k hk H) := by
  let F := orderedPlateauFlag e S t
  have htord (i v : J) (hlt : F.grade i < F.grade v) : (t i).re ≤ (t v).re :=
    le_of_not_gt fun h ↦ hlt.not_ge (F.ordered v i h).le
  have hprescribed := hord r Y D hd m R j b (m + 1) k hk H hDisc t ht hnn hplanes htwist
    e F.grade F.positive F.injective htord
  let V (u : J → ℂ) := lemma47SplitStandardModule e (orderedPlateauFlag e S u).grade
    (orderedPlateauFlag e S u).positive (orderedPlateauFlag e S u).injective
    (m + 1) k (fun i ↦ lt_of_lt_of_le (by decide) (hk i)) H u
  have he : plateauDominantParameters t = t := plateauDominantParameters_eq t hnn
  exact Eq.mpr (congrArg (fun u ↦ OrdinaryInduction.ComparisonData.IsPrescribedQuotient Y (V u)) he)
    hprescribed

set_option maxHeartbeats 9300000 in
set_option maxRecDepth 6000 in
/-- The retained discrete parameters and the actual fine characters give
the ordinary quotient, the moving subset, and all the inequalities of
Proposition 4.10 on a single separated dominant order. -/
theorem plateau_deformation
    (hRelScalar : RelativeLowestScalarStatement)
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    {paramRel : SymplecticParameterRelation}
    (hord : OrdinaryCorrespondenceStatement paramRel scalarDiscreteParameter)
    (hr : 0 < r)
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hδ : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (η : Fin r → ℤ) (hw : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (k : Fin R → ℕ) (hk : ∀ i, 2 ≤ k i) (e₀ : Coordinates R j b m ≃ Fin r)
    (hη : ∀ i, η i = (original ((m + 1 : ℕ) : ℤ) k).row (e₀.symm i))
    (μ : Fin n → ℤ) (hμ : Antitone μ) (hp : IsUpperPlateau μ p)
    (hm : m = p - retainedNegativeCount μ p)
    (hlen : (positiveIndices μ).card - p + r ≤ n)
    (hshift : ∀ i : Fin r, μ ⟨(positiveIndices μ).card - p + i.val, by omega⟩ = η i +
      (((positiveIndices μ).card : ℤ) - (negativeIndices μ).card - (p - retainedNegativeCount μ p : ℕ)))
    {D : RealFineSupport} (hd : paramRel r (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) D)
    (hcomp : D.compact = splitCompactProfile m j b k) (counts : D.Counts j b)
    {ℓ h : ℝ} (low : ∀ z ∈ D.blocks, z.2 ≤ ℓ) (lines : D.AtGap ℓ h)
    (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h) :
    RetainedSigns (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) δ η μ p hlen := by
  obtain _ | r := r
  · omega
  obtain ⟨hs, t, ht, planes, labels, twist⟩ := D.ordinary_parameters hk hcomp counts
  have hp₁ (i) : (((k i : ℝ) - 1) / 2, (t (.inl i)).re) ∈ D.planes := by
    rw [planes]
    exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ i))
  obtain ⟨L, tags, bounds, hsign₀, moving⟩ := lines
  obtain ⟨axis, hax⟩ := tags.matching (fun i ↦ (t (.inr i)).re) labels
  have hnn : ∀ i, 0 ≤ (t i).re := fun
    | .inl i => D.dominant _ (hp₁ i)
    | .inr i => (bounds (axis i)).1.trans_eq (hax i).2
  have hmℓ : (m : ℝ) ≤ ℓ := by
    by_cases h0 : m = 0
    · simpa [h0] using hℓ
    have hz : (m : ℝ) ∈ D.single := by
      rw [hs]
      exact Multiset.mem_map.mpr ⟨⟨m - 1, by omega⟩, Finset.mem_val.mpr (Finset.mem_univ _),
        by simp [Nat.cast_sub (show 1 ≤ m by omega)]⟩
    have hmem : (|(m : ℝ)|, |(m : ℝ)|) ∈ D.blocks :=
      Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem _ hz))))
    exact (le_abs_self _).trans (low _ hmem)
  have hplane (i) : |(t (.inl i)).re| + ((k i : ℝ) - 1) / 2 ≤ ℓ := by
    have hmem : (((k i : ℝ) - 1) / 2, |(t (.inl i)).re + ((k i : ℝ) - 1) / 2|) ∈ D.blocks :=
      Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (Multiset.mem_map_of_mem _ (hp₁ i)))))
    rw [abs_of_nonneg (hnn _)]
    exact (le_abs_self _).trans (low _ hmem)
  have hsign (i : Fin j) : |(t (.inr (.inl i))).re| ≤ ℓ := by
    rw [abs_of_nonneg (hnn _), ← (hax (.inl i)).2]
    exact (bounds _).2.resolve_right fun hx ↦ hsign₀ ⟨_, (hax (.inl i)).1.mpr rfl, hx⟩
  let S := Finset.univ.filter (fun i : Fin b ↦ h ≤ L.x (axis (.inr i)))
  have cut (i) : i ∈ S ↔ h ≤ (t (line i)).re := by simp [S, (hax (.inr i)).2]
  have hfixed (i) (hi : i ∉ S) : |(t (line i)).re| ≤ ℓ := by
    rw [abs_of_nonneg (hnn _), ← (hax (.inr i)).2]
    exact (bounds _).2.resolve_right fun hx ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  have hS : S.Nonempty := by
    obtain ⟨u, hu⟩ := moving
    obtain ⟨i | i, rfl⟩ := axis.surjective u
    · exact (hsign₀ ⟨_, (hax (.inl i)).1.mpr rfl, hu⟩).elim
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  let e := ordinarySplitFrame e₀
  obtain ⟨H, hH⟩ := holomorphic_series scalar_holomorphic_parameter m
  have hDisc : HasDiscreteParameter scalarDiscreteParameter m H.H.obj D.single :=
    (congrArg (HasDiscreteParameter scalarDiscreteParameter m H.H.obj) hs.symm).mp hH
  have hq := prescribed_quotient_of_plateau_parameters hord
    (ABPTV.inCoordinates (splitSymplecticPresentation (r + 1)) Y) D hd
    e S t k hk H.H.obj hDisc ht hnn planes twist
  refine hq.2.elim fun q₀ hq₀ ↦ ?_
  have hirr := hq.1
  obtain ⟨a, ha⟩ := hS
  have hr := (original_proposition410
    (hRelScalar := hRelScalar) (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) e k hk H.H H.simple H.positive H.v H.ne H.scalar H.lower
    δ η hw e₀ hη S a ha t μ hμ hp hm hlen hshift ℓ h hℓ hgap hmℓ
    (fun i ↦ (cut i).mp) hplane hsign hfixed ht (ABPTV.inCoordinates (splitSymplecticPresentation (r + 1)) Y) hirr hδ q₀ hq₀).2
  obtain ⟨γ, τ, ν, F, hF, hγ, _, _, hstrip, hν, hdiff, hout, u, v, hu, hv⟩ := hr
  exact ⟨γ, τ, ν, hγ, hstrip, hν, hdiff, hout, F, hF, ⟨u, hu⟩, v, hv⟩

end ClassicalFPP.SectionFour
