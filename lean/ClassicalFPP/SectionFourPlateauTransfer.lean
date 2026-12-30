import AlgebraicFPP.Symplectic.LowestForType
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.Symplectic.SplitPlateauStages
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourPlateauProfile
import ClassicalFPP.SectionFourPlateauDeformation
import ClassicalFPP.SectionFourPlateauParameters
import ClassicalFPP.SectionFourCentralCutSignTransfer
import Batteries.Tactic.OpenPrivate

/-! Bottom-layer comparison for the enlarged symplectic factor. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6500000
set_option cleanup.letToHave false
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

open WithConv TauCeti.Comodule RationalComodule SectionThree
open scoped OriginalCompactLeviRealPoints

open private centralCut_ordered_product_highest centralCut_zero_highest centralCut_residual_signs
  centralCut_tensor_signs centralCut_shift_coordinates from ClassicalFPP.SectionFourCentralCutSignTransfer
open private plateauCut_counts from ClassicalFPP.SectionFourPlateauSelectedWeight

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
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (Nat.succ m)))

variable (hord : OrdinaryCorrespondenceStatement HasSplitParameter scalarDiscreteParameter)
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (Nat.succ m)) X) (hH : H.Nondegenerate)
    {s j b : ℕ} (hlen : 2 * s + j + b = centralRank μ)
    (hform : CentralShape (centralWeight μ) s j b)
    {d : RealFineSupport} (hd : RealFineAt μ hμ X δ hX hδ hw h23 d)

section Proper
variable {p : ℕ} (hp : IsUpperPlateau μ p) (a : ℝ) (ha : 0 ≤ a)
    (hcut : ∀ i, plateauCutValue a (signedContent μ i) = 0 ↔ (site μ i).natAbs ≤ centralRank μ + 2 * p + 1)
    (hc : plateauCutValue a ∘ signedContent μ ≠ 0)
    (hinner : plateauCutValue a = centralContentValue ∨
      centralContentValue ∘ signedContent (retainedRow μ (plateauCutValue a)) ≠ 0)

include hμ hX hδ hw h23 hord hH hlen hform hd hp ha hcut hc hinner in
private theorem proper_plateau_induction
    (hRelScalar : RelativeLowestScalarStatement)
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (hcomp : (d.restrict (plateauCutValue a)).compact = splitCompactProfile (p - retainedNegativeCount μ p) j b (enlargedPlaneDegrees μ p s))
    (counts : d.Counts j b) {ℓ h : ℝ} (low : ∀ z ∈ (d.restrict (plateauCutValue a)).blocks, z.2 ≤ ℓ)
    (lines : d.AtGap ℓ h) (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (Nat.succ m)) D X) := by
  let F := plateauCutValue a
  let c := F ∘ signedContent μ
  let hm := plateauCutValue_monotone a
  let ho := plateauCutValue_odd a ha
  let C := contentTransformBottomLayerCartan n μ hμ F hm ho hc
  let I := contentTransformBottomLayerInput n μ hμ F hm ho hc X δ hX hδ hw
  let Z := (I).selectedLevi h23
  let e := zeroContentProductAxes c
  let r := (contentLevelIndexSet c 0).card
  let q := retainedNegativeCount μ p
  let m₀ := p - q
  let degrees := enlargedPlaneDegrees μ p s
  let k := (nonzeroContentIndexSet c).card
  let dₑ := c ∘ (e).symm ∘ Sum.inl
  let d₀ := c ∘ (e).symm ∘ Sum.inr
  let h₀ := zeroContentProductAxes_zero_grading c
  let Aₑ := compactLeviCoordinateAlgebra k dₑ
  let A₀ := compactLeviCoordinateAlgebra r d₀
  let Φ := zeroContentProductComplexHopfEquiv c
  let Ψ := zeroGradeCoordinateEquiv d₀ h₀
  let D₀ := originalNativeCompactWeightData r
  let ω := originalNativeCompactWeight n
  let ω₀ := originalNativeCompactWeight r
  let εₑ := compactLeviRealPointHom k dₑ
  let ε₀ := compactLeviRealPointHom r d₀
  let hεₑ := compactLeviRealPointHom_separating k dₑ
  let hε₀ := compactLeviRealPointHom_separating r d₀
  let θ₀ := (⟨(Z).lowestType.dim, (Z).lowestType.action, (Z).lowestType.simple⟩ :
    CompactType (compactLeviCoordinateAlgebra n c))
  obtain ⟨S,hY⟩ := Retained.plateau_stages μ hμ X δ hX hδ hw h23 d hd a ha hc H hH hinner
  let Y := zeroGradeObject (d₀) (h₀) S.W S.W_harishChandra
  let hAdapt := originalContentTransform_adapted n μ hμ F hm ho
  have hsep : ∀ i j, c ((e).symm (.inl i)) ≠ c ((e).symm (.inr j)) :=
    fun i j hij ↦ zeroContentProductAxes_abs_disjoint c i j (congrArg abs hij)
  obtain ⟨τ, σ, hprod, L, hF, hco⟩ :=
    originalCompactType_product_decomposition (Φ) εₑ ε₀ hεₑ hε₀ (θ₀)
  obtain ⟨hτ, hσ⟩ := originalCompactType_product_factor_occurrences (Φ) εₑ ε₀ hεₑ hε₀
    (θ₀) τ σ hprod S.Y.coaction S.W.coaction (Z).inducing.coaction S.E S.E_bijective (Z).lowest.1
  obtain ⟨u, hu⟩ := originalAdaptedCartan_native_matrix_of_highest n μ hμ c hc hAdapt C
    (Z).lowestType (Z).lowestWeight (Z).lowest.2.1
  obtain ⟨v, hv⟩ := originalCompactProduct_first_highest c e (Φ)
    (zeroContentProductComplexHopfEquiv_matrix c) hsep (zeroContentProductAxes_nonzero_mono c)
    τ σ (θ₀) _ L hF hco u hu
  obtain ⟨w, h₁⟩ := originalCompactProduct_spectator_highest c e (Φ)
    (zeroContentProductComplexHopfEquiv_matrix c) hsep (zeroContentProductAxes_zero_mono c)
    τ σ (θ₀) _ L hF hco u hu
  obtain ⟨hlow, hhighest⟩ := originalAdapted_zeroFactor_lowest_of_factors n μ hμ c hc hAdapt C
    S.Y.coaction S.W.coaction (Z).inducing S.E S.E_bijective (Z).lowestType (Z).lowestWeight (Z).lowest
    τ σ hτ hσ v w hv h₁
  let δ₀ := zeroGradeCompactType d₀ h₀ σ
  have hlow₀ : (D₀).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ₀ :=
    lowest_type_on_zeroGradeObject d₀ h₀ S.W S.W_harishChandra δ₀ hlow
  have hr := plateauCut_zero_card μ hμ hp a hcut
  have hp' := hp.1
  have hPQ := exterior_counts_le μ
  have hq := retainedNegativeCount_le μ p
  have hqp := retainedNegativeCount_le_plateau μ hμ p
  have hN : (positiveIndices μ).card - p + r = n - (negativeIndices μ).card + q := by
    dsimp only [r, c, F, q]
    rw [hr]; unfold centralRank; omega
  have hsize : (positiveIndices μ).card - p + r ≤ n := by omega
  have hrpos : 0 < r := by
    have hn := lines.nonempty
    rw [counts.2] at hn
    change 0 < (contentLevelIndexSet (plateauCutValue a ∘ signedContent μ) 0).card
    rw [hr, ← hlen]
    omega
  obtain ⟨u₀, hu₀⟩ := plateauCut_selected_enlarged_weight μ hμ hp hlen hform a ha hcut hc X δ hX hδ hw h23
  let E := u₀.trans (finCongr hr.symm)
  let η := (EnlargedCompactWeight.original (j := j) («b» := b) («m» := m₀)
    (((m₀ : ℕ) : ℤ) + 1) degrees).row ∘ E.symm
  have ix (i : Fin r) : (e).symm (.inr i) =
      (⟨(positiveIndices μ).card - p + i.val, by omega⟩ : Fin n) := by
    rw [zeroContentProductAxes_zero, plateauCut_zero_index μ hμ hp a hcut]
    rfl
  have hrow : originalNativeCompactWeightCoordinates n (Z).lowestWeight ∘ (e).symm ∘ Sum.inr =
      fun i : Fin r ↦ (η i : ℂ) := by
    funext i
    rw [Function.comp_apply, Function.comp_apply, zeroContentProductAxes_zero,
      plateauCut_zero_index μ hμ hp a hcut]
    have hi : u₀ (E.symm i) = Fin.cast hr i := by simp [E]
    exact hi ▸ hu₀ (E.symm i)
  have hw₀ : (D₀).IsHighestWeight δ₀ (ω₀ (fun i ↦ (η i : ℂ))) := by
    rw [← hrow]
    exact hhighest
  have hsh (i : Fin r) : μ ⟨(positiveIndices μ).card - p + i.val, by omega⟩ = η i +
      (((positiveIndices μ).card : ℤ) - (negativeIndices μ).card - (m₀ : ℕ)) := by
    let u := (e).symm (.inr i)
    have hi : c u = 0 := congrFun (zeroContentProductAxes_zero_grading c) i
    have hwgt : ω (fun j ↦ (μ j : ℂ)) = (Z).lowestWeight + (C).noncompactShift := (Z).weight_shift
    obtain ⟨hleft, hright⟩ := plateauCut_counts μ hμ hp a ha hcut
    have hz := congrArg (fun ξ : (C).Weight ↦ originalNativeCompactWeightCoordinates n ξ u) hwgt
    have hη : originalNativeCompactWeightCoordinates n (Z).lowestWeight u = η i := congrFun hrow i
    have hs : (((positiveIndices μ).card - p : ℕ) : ℤ) - ((negativeIndices μ).card - q : ℕ) =
        ((positiveIndices μ).card : ℤ) - (negativeIndices μ).card - (m₀ : ℕ) := by omega
    rw [originalNativeCompactWeight_coordinates, map_add, Pi.add_apply, hη,
      contentTransform_noncompactShift_coordinates n μ hμ F hm ho hc C u,
      symplecticRadicalWeightCoefficient_zero _ u hi, gradingSign_sum_counts, hleft, hright, hs] at hz
    rw [← ix i]
    exact_mod_cast hz
  obtain ⟨γ, τ', ν, hγ, _, hν, hdiff, hout, hres⟩ :=
    plateau_deformation
      (hRelScalar := hRelScalar) (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) hord hrpos Y δ₀ hlow₀ η hw₀ degrees
      (enlargedPlaneDegrees_ge_two μ p s) E (by intro i; simp [η, m₀, q]; rfl) μ hμ hp rfl hsize hsh
      hY hcomp counts low lines hℓ hgap
  let ξ : (C).Weight := (Z).lowestWeight + Sub.sub (α := (C).Weight) (ω (fun i ↦ (ν i : ℂ))) (I).weight
  have hξ : ∀ i, originalNativeCompactWeightCoordinates n ξ i =
      originalNativeCompactWeightCoordinates n Z.lowestWeight i + ((ν i : ℂ) - μ i) :=
    centralCut_shift_coordinates (W := (C).Weight) (originalNativeCompactWeightCoordinates n)
    (Z).lowestWeight (ω (fun i ↦ (ν i : ℂ))) (I).weight
    (originalNativeCompactWeight_coordinates n (fun i ↦ (ν i : ℂ)))
    (originalNativeCompactWeight_coordinates n (fun i ↦ (μ i : ℂ)))
  have hext (i : Fin k) : originalNativeCompactWeightCoordinates n ξ ((e).symm (.inl i)) =
      originalNativeCompactWeightCoordinates n (Z).lowestWeight ((e).symm (.inl i)) := by
    have outside := mt ((hcut _).trans (plateau_absSite_le_iff_interval μ hμ hp _)).mpr
      (zeroContentProductAxes_nonzero c i)
    change ¬ ((positiveIndices μ).card - p ≤ (e.symm (.inl i)).val ∧
      (e.symm (.inl i)).val < n - (negativeIndices μ).card + q) at outside
    rw [hξ, hout _ (by omega), sub_self, add_zero]
  have hinner (i : Fin r) : originalNativeCompactWeightCoordinates n ξ ((e).symm (.inr i)) = τ' i := by
    refine (hξ _).trans ?_
    have hη : originalNativeCompactWeightCoordinates n (Z).lowestWeight ((e).symm (.inr i)) = η i :=
      congrFun hrow i
    rw [hη, ix i, ← Int.cast_sub, hdiff]
    push_cast
    ring
  let γz := corestrictCompactType (Ψ).symm.toBialgHom.toCoalgHom (Ψ).symm.injective γ
  obtain ⟨π, hπ⟩ := exists_rationalProductCompactType εₑ ε₀ hεₑ hε₀ τ γz
  let T := productLeviCompactType (Φ) π
  have hh := centralCut_ordered_product_highest μ hμ c hc hAdapt C e (Φ)
    (zeroContentProductComplexHopfEquiv_matrix c)
    (zeroContentProductAxes_nonzero_mono c).monotone (zeroContentProductAxes_zero_mono c).monotone
    τ γz π hπ ξ (originalNativeCompactWeightCoordinates n (Z).lowestWeight ∘ (e).symm ∘ Sum.inl)
    (fun i ↦ (τ' i : ℂ)) hext hinner ⟨v, hv⟩ (centralCut_zero_highest d₀ h₀ γ _ hγ)
  have hs := centralCut_residual_signs d₀ h₀ S.W S.W_irreducible S.W_harishChandra
    S.HW S.HW_ne_zero σ γ hres
  obtain ⟨hocc, u, v, hsign⟩ := centralCut_tensor_signs (R := compactLeviCoordinateAlgebra n c)
    (R₁ := Aₑ) (R₂ := A₀) (Φ) S εₑ ε₀ hεₑ hε₀ (compactLeviRealPointHom_fixed k dₑ)
    (continuous_compactLeviRealPointHom_evaluation k dₑ) τ σ γz hτ (Z).lowestType π hprod hπ hs
  exact trivialLine_first_level_of_selected_signs I h23 hν rfl H hH S.b S.b_nondegenerate T hocc hh u v hsign

end Proper

include hμ hX hδ hw h23 hord hH hlen hform hd in
theorem oriented_enlarged_induction
    (hRelScalar : RelativeLowestScalarStatement)
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (hcomp : d.compact = Finset.univ.val.map (signedContent μ))
    {ℓ h : ℝ} (bound : d.ChainBound μ ℓ) (counts : d.Counts j b)
    (lines : d.AtGap ℓ h) (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h) :
    IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (Nat.succ m)) D X) := by
  obtain ⟨p, hp⟩ := exists_upperPlateau μ hμ
  obtain ⟨a, ha, hcut, hinner⟩ := exists_plateau_cut_with_inner μ hμ hp
  let F := plateauCutValue a
  have profile := plateau_restricted_profile μ hμ hp a hcut hlen hform
  have hcpt : (d.restrict F).compact =
      splitCompactProfile (p - retainedNegativeCount μ p) j b (enlargedPlaneDegrees μ p s) :=
    (d.restrict_compact F (plateauCutValue_odd a ha)).trans (by rw [hcomp]; exact profile)
  have small (x y) (hz : (x, y) ∈ d.blocks) (hx : F x = 0) : y ≤ ℓ := by
    obtain ⟨i, hi, hb⟩ := bound x y hz
    have hi₀ : F (signedContent μ i) = 0 := by
      rw [← hi, ← oddMonotone_abs F (plateauCutValue_monotone a) (plateauCutValue_odd a ha)] at hx
      exact abs_eq_zero.mp hx
    obtain ⟨u, hu, hv⟩ := plateau_retained_content_chain_anchor μ hμ hp i ((hcut i).mp hi₀)
    exact hb u hu hv
  by_cases hc : F ∘ signedContent μ ≠ 0
  · refine proper_plateau_induction
      (hRelScalar := hRelScalar) (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) μ hμ X δ hX hδ hw h23 hord H hH hlen hform hd
      hp a ha hcut hc hinner hcpt counts ?_ lines hℓ hgap
    rintro ⟨x, y⟩ hz
    rw [RealFineSupport.restrict_blocks d F (plateauCutValue_odd a ha)] at hz
    exact small x y (Multiset.mem_filter.mp hz).1 (Multiset.mem_filter.mp hz).2
  have he := not_ne_iff.mp hc
  obtain ⟨hP, hQ⟩ := plateauCut_whole_counts μ hμ hp a hcut he
  obtain ⟨E, hE⟩ := plateauCut_whole_enlarged_weight μ hμ hp hlen hform a hcut he
  have hq := retainedNegativeCount_le_plateau μ hμ p
  have hcpt' : d.compact = (d.restrict F).compact := by
    rw [RealFineSupport.restrict_compact d F (plateauCutValue_odd a ha), hcomp]
    symm
    apply Multiset.filter_eq_self.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact congrFun he i
  have low : ∀ z ∈ d.blocks, z.2 ≤ ℓ := by
    rintro ⟨x,y⟩ hz
    obtain ⟨i, hi, _⟩ := bound x y hz
    apply small x y hz
    rw [← hi, ← oddMonotone_abs F (plateauCutValue_monotone a) (plateauCutValue_odd a ha),
      show F (signedContent μ i) = 0 from congrFun he i, abs_zero]
  have hs : (positiveIndices μ).card - p + n ≤ n := by omega
  have hshift (i : Fin n) : μ ⟨(positiveIndices μ).card - p + i.val, by omega⟩ =
      μ i + (((positiveIndices μ).card : ℤ) - (negativeIndices μ).card - (p - retainedNegativeCount μ p : ℕ)) := by
    rw [show (⟨(positiveIndices μ).card - p + i.val, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega)]
    omega
  obtain ⟨γ, _, _, hγ, hstrip, _, _, _, F₀, _, ⟨u, hu⟩, v, hv⟩ :=
    plateau_deformation
      (hRelScalar := hRelScalar) (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) hord (Nat.succ_pos m) X δ hδ μ hw (enlargedPlaneDegrees μ p s)
      (enlargedPlaneDegrees_ge_two μ p s) E (by intro i; simpa using hE (E.symm i))
      μ hμ hp rfl hs hshift (RealFineAt.parameter n μ hμ X δ hX hδ hw h23 hd) (hcpt'.trans hcpt) counts low lines hℓ hgap
  exact original_first_level_of_pair_signs hX H hH hδ
    (original_horizontalTwoStrip_neighbor _ γ hstrip hw hγ) F₀ u v hu hv

end ClassicalFPP.SectionFour
