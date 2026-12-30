import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourOriginalLeviCompactRho
import ClassicalFPP.SectionFourOriginalTwistWeights
import ClassicalFPP.SectionFourOriginalTwistLowest
import ClassicalFPP.SectionFourExplicitLocalReversal

/-! Preservation of the actual original compact Levi norm and its lowest
types under reversal of one local unitary parallelogram. -/

noncomputable section
open Langlands.HarishChandra
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical ComplexConjugate

set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem local_level_map {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (f : Fin n → ℝ) :
    Finset.univ.val.map (fun t ↦ f (contentLevelIndex c a t)) =
      (contentLevelIndexSet c a).val.map f := by
  have h : Finset.univ.val.map (contentLevelIndex c a) = (contentLevelIndexSet c a).val :=
    congrArg Finset.val (Finset.map_orderEmbOfFin_univ (contentLevelIndexSet c a) rfl)
  rw [← h, Multiset.map_map]
  rfl

private theorem local_negative_level_map {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (f : Fin n → ℝ) :
    Finset.univ.val.map (fun t ↦ f (contentNegativeLevelIndex c a t)) =
      (contentLevelIndexSet c (-a)).val.map f := by
  rw [← local_level_map c (-a) f]
  change Finset.univ.val.map ((fun t ↦ f (contentLevelIndex c (-a) t)) ∘ Fin.revPerm) = _
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification
variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "c" => signedContent μ
local notation "D" => originalNativeCompactWeightData n
local notation "P" => originalSymplecticCartanPair n
local notation "Q" => originalContentParabolic n μ hμ hc
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "W" => Module.Dual ℂ (originalNativeCompactCartan n)
local notation "ψ" => originalNativeCompactWeightCoordinates n
local notation "χ" => originalCommonDeterminantCharacter n μ
variable (C : BottomLayerCartan (originalNativeCompactWeightData n)
  (originalContentParabolic n μ hμ hc))
local notation "ω" => (originalNativeCompactWeight n : (Fin n → ℂ) → C.Weight)
local notation "κ" => (originalCommonDeterminantWeight n μ hμ hc C : C.Weight)

/-- The native weight after subtracting the actual noncompact determinant
shift and applying the actual common determinant character. -/
def originalContentTwistedWeight (ν : Fin n → ℤ) : C.Weight :=
  let w : C.Weight := ω (fun i ↦ (ν i : ℂ))
  w - C.noncompactShift + κ

/-- Coordinates of the noncompact shift on the actual original compact Cartan. -/
theorem originalContent_noncompactShift_coordinates (i : Fin n) :
    ψ C.noncompactShift i = (symplecticRadicalWeightCoefficient c i : ℂ) := by
  have hcoord :
      originalNativeCompactCartanCoordinates n (originalNativeCompactCartanBasis n i) =
        Pi.single i (1 : ℂ) := by
    change originalNativeCompactCartanCoordinates n
      ((originalNativeCompactCartanCoordinates n).symm ((Pi.basisFun ℂ (Fin n)) i)) = _
    rw [(originalNativeCompactCartanCoordinates n).apply_symm_apply]
    ext j
    simp
  change C.noncompactShift (originalNativeCompactCartanBasis n i) = _
  rw [originalContent_noncompactShift n μ hμ hc C _, hcoord]
  simp [Pi.single_apply, mul_ite, eq_comm]

/-- Every coordinate is computed from the selected original content
grading, including all zero and complementary levels. -/
theorem originalContentTwistedWeight_coordinates (ν : Fin n → ℤ) (i : Fin n) :
    ψ (originalContentTwistedWeight n μ hμ hc C ν) i =
      (ν i : ℂ) - (symplecticRadicalWeightCoefficient c i : ℂ) +
        ((n + 1 : ℕ) : ℂ) * (gradingSign (c i) : ℂ) := by
  unfold originalContentTwistedWeight
  simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply,
    originalNativeCompactWeight_coordinates]
  rw [originalContent_noncompactShift_coordinates n μ hμ hc C i,
    originalCommonDeterminantWeight_coordinates n μ hμ hc C i]

/-- The shifted actual Levi coordinate on the positive fibre is precisely
the unitary top shifted coordinate. -/
theorem originalContentTwistedWeight_top_shifted_coordinate
    (a : ℝ) (ha : 0 < a) (ν : Fin n → ℤ)
    (t : Fin (contentLevelIndexSet c a).card) :
    ψ (originalContentTwistedWeight n μ hμ hc C ν + (2 : ℕ) • C.leviRhoCompact)
      (contentLevelIndex c a t) =
        (unitaryTopSite (contentLocalTwistedWeight c a ν) t : ℂ) := by
  rw [map_add, Pi.add_apply, originalContentTwistedWeight_coordinates,
    originalContentCartan_leviRhoCompact_level_coordinates n μ hμ hc C a t,
    contentLevelIndex_level c a t, gradingSign_of_pos ha]
  simp only [Int.cast_one, mul_one, unitaryTopSite, contentLocalTwistedWeight]
  push_cast
  ring

/-- The shifted native coordinate on the decreasing negative fibre is
the negative of the unitary bottom shifted coordinate. -/
theorem originalContentTwistedWeight_bottom_shifted_coordinate
    (a : ℝ) (ha : 0 < a) (ν : Fin n → ℤ)
    (t : Fin (contentLevelIndexSet c (-a)).card) :
    ψ (originalContentTwistedWeight n μ hμ hc C ν + (2 : ℕ) • C.leviRhoCompact)
      (contentNegativeLevelIndex c a t) =
        -(unitaryBottomSite (contentLocalTwistedWeight c a ν) t : ℂ) := by
  rw [map_add, Pi.add_apply, originalContentTwistedWeight_coordinates,
    originalContentCartan_leviRhoCompact_negative_coordinates n μ hμ hc C a t,
    contentNegativeLevelIndex_level c a t, gradingSign_of_neg (neg_neg_of_pos ha)]
  simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one,
    unitaryBottomSite, contentLocalTwistedWeight]
  push_cast
  ring

private theorem native_norm_eq_sum (ξ : W) :
    originalNativeCompactWeightForm n ξ ξ = ∑ i : Fin n, Complex.normSq (ψ ξ i) := by
  rw [originalNativeCompactWeightForm_apply]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
  apply Finset.sum_congr rfl
  intro i _
  exact (congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z := ψ ξ i))).symm

private theorem local_normSq_multiset (a : ℝ) (ha : 0 < a) (ν : Fin n → ℤ) :
    (contentLevelIndexSet c a).val.map (fun i ↦ Complex.normSq
      (ψ (originalContentTwistedWeight n μ hμ hc C ν + (2 : ℕ) • C.leviRhoCompact) i)) +
    (contentLevelIndexSet c (-a)).val.map (fun i ↦ Complex.normSq
      (ψ (originalContentTwistedWeight n μ hμ hc C ν + (2 : ℕ) • C.leviRhoCompact) i)) =
      (unitaryShiftedSites (contentLocalTwistedWeight c a ν)).map (fun x ↦ x ^ 2) := by
  rw [← local_level_map, ← local_negative_level_map]
  simp only [unitaryShiftedSites, Multiset.map_add, Multiset.map_map, Function.comp_def]
  congr 1
  · apply Multiset.map_congr rfl
    intro t _
    rw [originalContentTwistedWeight_top_shifted_coordinate n μ hμ hc C a ha ν t]
    simp only [Complex.normSq_ofReal, pow_two]
  · apply Multiset.map_congr rfl
    intro t _
    rw [originalContentTwistedWeight_bottom_shifted_coordinate n μ hμ hc C a ha ν t]
    simp only [Complex.normSq_neg, Complex.normSq_ofReal, pow_two]

/-- Equality of the local unitary shifted multisets and a fixed
complement imply equality of the actual full compact Levi quadratic norms. -/
theorem originalContentTwistedWeight_local_norm_eq
    (a : ℝ) (ha : 0 < a) (ν : Fin n → ℤ)
    (hlocal : unitaryShiftedSites (contentLocalTwistedWeight c a ν) =
      unitaryShiftedSites (contentLocalTwistedWeight c a μ))
    (houtside : ∀ i, c i ≠ a → c i ≠ -a → ν i = μ i) :
    (D).weightForm
      (originalContentTwistedWeight n μ hμ hc C ν + (2 : ℕ) • C.leviRhoCompact)
      (originalContentTwistedWeight n μ hμ hc C ν + (2 : ℕ) • C.leviRhoCompact) =
    (D).weightForm
      (originalContentTwistedWeight n μ hμ hc C μ + (2 : ℕ) • C.leviRhoCompact)
      (originalContentTwistedWeight n μ hμ hc C μ + (2 : ℕ) • C.leviRhoCompact) := by
  let f (ρ : Fin n → ℤ) (i : Fin n) : ℝ := Complex.normSq
    (ψ (originalContentTwistedWeight n μ hμ hc C ρ + (2 : ℕ) • C.leviRhoCompact) i)
  have hd : Disjoint (contentLevelIndexSet c a) (contentLevelIndexSet c (-a)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    linarith
  let S := (contentLevelIndexSet c a).disjUnion (contentLevelIndexSet c (-a)) hd
  have hlevel : S.val.map (f ν) = S.val.map (f μ) := by
    change ((contentLevelIndexSet c a).val + (contentLevelIndexSet c (-a)).val).map _ =
      ((contentLevelIndexSet c a).val + (contentLevelIndexSet c (-a)).val).map _
    simp only [Multiset.map_add]
    exact (local_normSq_multiset n μ hμ hc C a ha ν).trans
      ((congrArg (Multiset.map (fun x : ℝ ↦ x ^ 2)) hlocal).trans
        (local_normSq_multiset n μ hμ hc C a ha μ).symm)
  have he : Finset.univ.val.map (f ν) = Finset.univ.val.map (f μ) := by
    apply full_axis_multiset_eq_of_level_and_complement S _ _ hlevel
    intro i hi
    have hn : c i ≠ a ∧ c i ≠ -a := by
      simpa only [S, Finset.mem_disjUnion, contentLevelIndexSet, Finset.mem_filter,
        Finset.mem_univ, true_and, not_or] using hi
    unfold f
    simp only [map_add, Pi.add_apply, originalContentTwistedWeight_coordinates,
      houtside i hn.1 hn.2]
  change originalNativeCompactWeightForm n _ _ = originalNativeCompactWeightForm n _ _
  rw [native_norm_eq_sum, native_norm_eq_sum]
  exact congrArg Multiset.sum he

/-- Reversal of the actual local parallelogram preserves the full
compact Levi quadratic norm, with every exterior level retained. -/
theorem originalContentTwistedWeight_reversed_norm_eq
    (a : ℝ) (ha : 0 < a)
    (d : UnitaryBlockDatum (contentLevelIndexSet c a).card (contentLevelIndexSet c (-a)).card)
    (k : Fin d.length) (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hlocal : contentLocalTwistedWeight c a μ = d.lowestWeight) :
    (D).weightForm
      (originalContentTwistedWeight n μ hμ hc C (contentLocalReversedRow c a d k μ) +
        (2 : ℕ) • C.leviRhoCompact)
      (originalContentTwistedWeight n μ hμ hc C (contentLocalReversedRow c a d k μ) +
        (2 : ℕ) • C.leviRhoCompact) =
    (D).weightForm
      (originalContentTwistedWeight n μ hμ hc C μ + (2 : ℕ) • C.leviRhoCompact)
      (originalContentTwistedWeight n μ hμ hc C μ + (2 : ℕ) • C.leviRhoCompact) := by
  apply originalContentTwistedWeight_local_norm_eq n μ hμ hc C a ha
    (contentLocalReversedRow c a d k μ) _ (contentLocalReversedRow_outside_level c a d k μ)
  rw [contentLocalReversedRow_twistedWeight c a d k ha μ hlocal, hlocal]
  exact unitaryParallelogram_reversed_shiftedSites d k hd hk

variable {X : HC.{0} (splitSymplecticPresentation n).pair}

/-- The weight-shift identity supplied by Theorem 2.3 identifies the
native twisted weight for every original row, including a reversed row. -/
theorem originalContentTwistedWeight_selected
    {w lambdaA : C.Weight} (Z : ABPTV.CorrespondingLeviDatum C X w lambdaA)
    (hw : w = ω (fun i ↦ (μ i : ℂ))) (ν : Fin n → ℤ) :
    let wν : C.Weight := ω (fun i ↦ (ν i : ℂ))
    let wμ : C.Weight := ω (fun i ↦ (μ i : ℂ))
    originalContentTwistedWeight n μ hμ hc C ν =
      (Z.lowestWeight + (wν - wμ)) + κ := by
  intro wν wμ
  have hshift : wμ = Z.lowestWeight + C.noncompactShift :=
    hw.symm.trans Z.weight_shift
  have hz : Z.lowestWeight = wμ - C.noncompactShift := by
    exact eq_sub_iff_add_eq.mpr hshift.symm
  change wν - C.noncompactShift + κ = _
  rw [hz]
  abel

/-- Once the reversed prescribed actual compact type occurs with its
prescribed highest weight, it is lowest in the same actual twisted Levi
module. The norm equality is proved from the local reversal. -/
theorem originalSelectedLevi_local_reversal_isLowest
    {w lambdaA : C.Weight} (Z : ABPTV.CorrespondingLeviDatum C X w lambdaA)
    (hw : w = ω (fun i ↦ (μ i : ℂ)))
    (a : ℝ) (ha : 0 < a)
    (d : UnitaryBlockDatum (contentLevelIndexSet c a).card (contentLevelIndexSet c (-a)).card)
    (k : Fin d.length) (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hlocal : contentLocalTwistedWeight c a μ = d.lowestWeight)
    (τ₀ τ₁ : LeviCompactType B)
    (hlow : C.IsLeviLowest (pairCharacterTwist χ Z.inducing) τ₀ (Z.lowestWeight + κ))
    (hocc : τ₁.Occurs (pairCharacterTwist χ Z.inducing).coaction) :
    let wν : C.Weight := ω (fun i ↦ (contentLocalReversedRow c a d k μ i : ℂ))
    let wμ : C.Weight := ω (fun i ↦ (μ i : ℂ))
    ∀ (hhighest : C.IsLeviHighestWeight τ₁ ((Z.lowestWeight + (wν - wμ)) + κ)),
    C.IsLeviLowest (pairCharacterTwist χ Z.inducing) τ₁
      ((Z.lowestWeight + (wν - wμ)) + κ) := by
  intro wν wμ hhighest
  refine ⟨hocc, hhighest, ?_⟩
  intro σ η hσ hη
  have he := originalContentTwistedWeight_reversed_norm_eq n μ hμ hc C a ha d k hd hk hlocal
  rw [originalContentTwistedWeight_selected n μ hμ hc C Z hw (contentLocalReversedRow c a d k μ),
    originalContentTwistedWeight_selected n μ hμ hc C Z hw μ] at he
  simp only [sub_self, add_zero] at he
  exact he.trans_le (hlow.2.2 σ η hσ hη)

/-- For the actual selected Levi datum the original twisted minimum is
automatic. Thus reversed occurrence and its prescribed highest weight
suffice to obtain a lowest type in the same selected twisted module. -/
theorem originalSelectedLevi_local_reversal_lowest_of_occurrence
    {w lambdaA : C.Weight} (Z : ABPTV.CorrespondingLeviDatum C X w lambdaA)
    (hw : w = ω (fun i ↦ (μ i : ℂ)))
    (a : ℝ) (ha : 0 < a)
    (d : UnitaryBlockDatum (contentLevelIndexSet c a).card (contentLevelIndexSet c (-a)).card)
    (k : Fin d.length) (hd : d.IsValid) (hk : (d.block k).IsParallelogram)
    (hlocal : contentLocalTwistedWeight c a μ = d.lowestWeight)
    (τ : LeviCompactType B)
    (hocc : τ.Occurs (pairCharacterTwist χ Z.inducing).coaction) :
    let wν : C.Weight := ω (fun i ↦ (contentLocalReversedRow c a d k μ i : ℂ))
    let wμ : C.Weight := ω (fun i ↦ (μ i : ℂ))
    ∀ (hhighest : C.IsLeviHighestWeight τ ((Z.lowestWeight + (wν - wμ)) + κ)),
      C.IsLeviLowest (pairCharacterTwist χ Z.inducing) τ
        ((Z.lowestWeight + (wν - wμ)) + κ) := by
  intro wν wμ hhighest
  have hlow := (original_commonTwist_lowest_iff n μ hμ hc C
    Z.inducing Z.irreducible Z.lowestType Z.lowestWeight).mpr Z.lowest
  exact originalSelectedLevi_local_reversal_isLowest n μ hμ hc C Z hw a ha d k hd hk
    hlocal (characterTwistLeviType (χ).value Z.lowestType) τ hlow hocc hhighest

end ClassicalFPP.SectionFour
