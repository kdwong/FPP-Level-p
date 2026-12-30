import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourTrivialAffineQuotientSigns
import ClassicalFPP.SectionFourTrivialPrescribedStandardEndpoints
import ClassicalFPP.SectionFourTrivialPrescribedDeformationData
import ClassicalFPP.SectionFourTrivialPrescribedStageModules
import ClassicalFPP.SectionThreeAlgebraicForwardCocycle
import ClassicalFPP.SectionFourTrivialDetectionWithAmbientStrip
import ClassicalFPP.SectionThreeAlgebraicStandardQuotientSigns
import ClassicalFPP.SectionFourTrivialFirstLevel
import ClassicalFPP.SectionFourTrivialAlgebraicQuotientForm
import ClassicalFPP.SectionFourTrivialCoefficientCartanInvolution
import ClassicalFPP.SectionFourTrivialPrescribedOppositePairing
import ClassicalFPP.SectionFourTrivialInducingPositiveForm
import ClassicalFPP.SectionFourTrivialPrescribedIntermediate
import ClassicalFPP.SectionFourOriginalHighestDominance
import ClassicalFPP.SectionFourTrivialPrescribedWallParameters
import ClassicalFPP.SectionFourTrivialIsotypicDimensionFromMultiplicity
import ClassicalFPP.ExactCompactMultiplicities

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups CategoryTheory Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option cleanup.letToHave true

namespace ClassicalFPP.SectionFour

set_option allowUnsafeReducibility true in
attribute [local irreducible] lemma47SplitInducingCoefficient
  OrdinaryInduction.NormalizedData.parameterFunctor
  prescribedComplementaryStandardModule prescribedIntermediateLocalStandard
  prescribedIntermediateRestriction prescribedIntermediateAmbientShift prescribedIntermediateLocalShift

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n p r m R l b : ℕ}

local notation "rank" => r + 1
local notation "I" => @lemma47SplitBlockAxes R l b
local notation "J" => Lemma47SplitBlock R l b
local notation "C" => compactSymplecticCoordinateAlgebra rank
local notation "Cℂ" => ℂ ⊗[ℝ] C
local notation "P" => originalSymplecticCartanPair rank
local notation "K" => WithConv (C →ₐ[ℝ] ℝ)
local notation "κ" => complexPointHom C
local notation "ρ" c => ((pointRepresentation c).comp κ)
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin rank) ℝ
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin (r + 1))
    (d : Lemma47SplitBlock R l b → ℝ)
    (hd : ∀ i, 0 < d i) (he : Function.Injective d) (S : Finset (Fin b))

local notation "x" => lemma47SplitAxis I e d
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) («I» := Fin (r + 1))
local notation "MovingAxes" => S.map (plateauTrivialLineAxis e)
local notation "N" => (complementaryWallTimes x MovingAxes).card
local notation "sidx" j => (Option.some (α := Fin (N + 1)) j)
local notation "τweight" τ => originalNativeCompactWeight rank (fun i ↦ (τ i : ℂ))
local notation "SympConj" => originalSymplecticPairConjugation rank

private def lowestMultiplicityOneOnPair (δ : CompactType C)
    (X : Representations.{0} (P).pairCoordinates) : Prop :=
  letI := δ.action
  letI := X.coaction
  Module.finrank ℂ (TauCeti.Comodule.Hom ℂ Cℂ (Fin δ.dim → ℂ) X.V) = 1

private def restrictOriginalPointEquiv {X Y : Representations (P).pairCoordinates}
    (F : (pointRepresentation X.coaction).Equiv (pointRepresentation Y.coaction)) :
    Representation.Equiv (ρ X.coaction) (ρ Y.coaction) :=
  Representation.Equiv.mk F.toLinearEquiv (fun k ↦ F.toIntertwiningMap.isIntertwining' (κ k))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3200 in
/-- On a prescribed family, injectivity of the adjacent operators on
the candidate compact types gives the signs on the selected quotient
and the horizontal strip for the same detecting type. -/
theorem plateauTrivialLine_signs_of_adjacent_injective
    (k : Fin R → ℕ) (hk₂ : ∀ i, 2 ≤ k i)
    (H : HC.{0} (splitSymplecticPresentation m).pair) (hH : (ABPTV.inCoordinates (splitSymplecticPresentation m) H).IsIrreducible)
    (hHpos : ABPTV.IsUnitarizable (splitSymplecticPresentation m) H)
    (uH : H.obj.V) (huH : uH ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) H).coaction X uH = (((m + 1 : ℕ) : ℂ) * X.trace) • uH)
    (hlower : ∀ X : symmetricMatrices (Fin m), H.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) uH = 0)
    (δ : CompactType C) (η : Fin rank → ℤ)
    (hδ : (originalNativeCompactWeightData rank).IsHighestWeight δ (τweight η))
    (e₀ : EnlargedCompactWeight.Coordinates R l b m ≃ Fin rank)
    (hη : ∀ i, η i = (EnlargedCompactWeight.original ((m + 1 : ℕ) : ℤ) k).row (e₀.symm i))
    (hcap : η 0 ≤ (m + 1 : ℕ))
    (a : Fin b) (ha : a ∈ S) (t : J → ℂ)
    (μ : Fin n → ℤ) (hμ : Antitone μ) (hp : IsUpperPlateau μ p)
    (hm : m = p - retainedNegativeCount μ p)
    (hlen : (positiveIndices μ).card - p + rank ≤ n)
    (hηshift : ∀ i : Fin rank, μ ⟨(positiveIndices μ).card - p + i.val, by
      have := i.isLt; omega⟩ = η i +
        (((positiveIndices μ).card : ℤ) - (negativeIndices μ).card -
          (p - retainedNegativeCount μ p : ℕ)))
    (s : ComplementaryWallSequence x MovingAxes)
    (href : ∀ i j : Fin rank ⊕ Fin rank,
      w (trivialLineMovingGrading MovingAxes) i < w (trivialLineMovingGrading MovingAxes) j → w x i < w x j)
    (Q : Ray → Representations (P).pairCoordinates)
    (hQ : ∀ v, (Q v).IsIrreducible)
    (hlowest : ∀ v, δ.Occurs (Q v).coaction) :
    let hk : ∀ i, 0 < k i := fun i ↦ lt_of_lt_of_le (by decide) (hk₂ i)
    let Z := lemma47SplitInducingCoefficient e d hd he (m + 1) k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
    ∀ A : PrescribedTrivialLineDeformationData e d hd he S t s href Z δ Q,
    (∀ (γ : CompactType C) (τ : Fin rank → ℤ),
      (originalNativeCompactWeightData rank).IsHighestWeight γ (τweight τ) →
      γ.Occurs (compactPieriTensorCoaction δ (lemma47SymmetricSquare rank)) →
      τ 0 ≤ (m + 1 : ℕ) + 1 → IsHorizontalTwoStrip η τ →
      ∀ (v : Ray) (i : Fin N), Function.Injective (Representations.compactMultiplicityMap κ (ρ γ.action)
        (A.family.operator v (sidx i.castSucc) (sidx i.succ) (A.adjacentRegular v _ _ (Nat.le_succ i.val))))) →
    HasFiniteMultiplicities (Q zeroRay).coaction →
    (∀ i, conj (t i) = t i) → PrescribedTrivialLineSignConclusion δ Q η μ m p hlen := by
  intro hk Z A hinj hfin ht
  let Std (v : Ray) := prescribedComplementaryStandardModule e d hd he S s href Z t (v.val : ℂ)
  let F := A.family
  let hfront := A.frontRegular
  let hlong := A.longRegular
  let hreg := A.adjacentRegular
  let hfirst := A.intermediate
  let q := A.quotient
  let hq := A.quotientSurjective
  let hlongimage := A.longImage
  obtain ⟨b₀, hb₀, hp₀, hskew⟩ := exists_lemma47SplitInducingCoefficient_positiveRealForm
    e d hd he (m + 1) k hk H hHpos
  obtain ⟨U, hU, hUc⟩ := exists_lemma47SplitInducingCoefficient_cartanEquiv e d hd he
    (m + 1) k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)
  have hmixed (v : Ray) :=
    exists_prescribedComplementaryMixedPairing e d hd he S s href Z U hU hUc
      b₀ hb₀ hp₀ hskew t (v.val : ℂ) (by
        rintro (i | i)
        · simp [plateauTrivialLineParameters, ht]
        · rcases i with i | i
          · simp [plateauTrivialLineParameters, ht]
          · by_cases hi : i ∈ S <;> simp [plateauTrivialLineParameters, ht, hi])
  let hκ := compactOriginalRealPoints_separating_family rank
  let A₀ (v : Ray) := F.operator v none (sidx (Fin.last N)) (hlong v)
  let lowestMultiplicityOne := lowestMultiplicityOneOnPair (r := r) δ
  have compactMultiplicityOne (Y : Representations.{0} (P).pairCoordinates)
      (h : lowestMultiplicityOne Y) :
      Module.finrank ℂ (IntertwiningMap (ρ δ.action) (ρ Y.coaction)) = 1 :=
    (restrictionHomEquiv κ hκ δ.action Y.coaction).finrank_eq.symm.trans h
  let Y (z : J → ℂ) :=
    ((lemma47SplitNormalizedData x).parameterFunctor
      (lemma47SplitDeterminantParameters x d z) (P).preservesBracket).obj
      (lemma47SplitInducingCoefficient e d hd he (m + 1) k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H))
  have hY (z : J → ℂ) : lowestMultiplicityOne (Y z) :=
    lemma47_original_multiplicity e d hd he (m + 1) (Nat.succ_pos m)
      k hk H hH uH huH hscalar hlower δ η e₀ hη hδ z
  have hStd (v : Ray) :=
    prescribedComplementaryStandardModule_original e d hd he S s href
      (lemma47SplitInducingCoefficient e d hd he (m + 1) k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H)) t (v.val : ℂ)
  have hm₁ (v : Ray) : lowestMultiplicityOne (Std v none) :=
    (congrArg lowestMultiplicityOne (hStd v)).mpr (hY (plateauTrivialLineParameters S t (v.val : ℂ)))
  have himage (v : Ray) : ∃ e : Representations.intertwinerImage (A₀ v) ≅ Q v,
      Representations.intertwinerToImage (A₀ v) ≫ e.hom = q v :=
    Representations.exists_prescribedQuotientIso_of_longImage (A₀ v) (q v) (hq v) (hQ v)
      (hlongimage v).1 (originalCompact_isLinearlyReductive_algebraic rank)
      δ.action (hlowest v) (hlongimage v).2 (hm₁ v)
  have hforms (v : Ray) : ∃ B : (Q v).InvariantHermitianForm SympConj,
      B.toForm.Nondegenerate ∧
      ∀ u : δ.isotypic (Std v none).coaction, u ≠ 0 →
        let z := Representations.linearMap (q v) u.val
        0 < (B.toForm z z).re := by
    obtain ⟨E, hE⟩ := himage v
    obtain ⟨B, E₀, H₀, hB, hs₀, hp₀, hE₀, hBK, hBL⟩ := hmixed v
    have hm₀ := compactMultiplicityOne (Std v none) (hm₁ v)
    exact original_normalizedQuotientForm_of_mixed_pairing (hQ v) (A₀ v) (q v) (hq v)
      E hE δ hm₀ (original_longOperator_nonzero_on_lowest (A₀ v) δ (hlongimage v).2)
      B hB hBK hBL E₀ H₀ hs₀ hp₀ hE₀
  let B (v : Ray) := Classical.choose (hforms v)
  have hB (v : Ray) : (B v).toForm.Nondegenerate := (Classical.choose_spec (hforms v)).1
  have hpositive (v : Ray) := (Classical.choose_spec (hforms v)).2
  obtain ⟨γ, τ, ν, hγ, hocc, hbound, hstrip, hν, hdiff, hout, hfamily⟩ :=
    plateauTrivialLine_detecting_real_direction_and_ambient_strip e d hd he
      k hk H hH uH huH hscalar hlower δ η hδ e₀ hη hcap S a ha t μ hμ hp hm hlen hηshift
  let A₁ (v : Ray) := F.operator v none (sidx 0) (hfront v)
  obtain ⟨M, hR⟩ := hfirst
  have hI := prescribedIntermediateFactor_constant_of_initial_operator e d hd he S s href Z t A₁ M hR
  let eI (v : Ray) := restrictOriginalPointEquiv
    (prescribedIntermediateAmbientShift e d hd he S s href Z false t (v.val : ℂ))
  let fI (v : Ray) := restrictOriginalPointEquiv
    (prescribedIntermediateAmbientShift e d hd he S s href Z true t (v.val : ℂ))
  let d₀ := Module.finrank ℂ (Representations.compactMultiplicityMap κ (ρ γ.action) (A₁ zeroRay)).range
  let U₀ (v : Ray) :
      (Representations.compactMultiplicityMap κ (ρ γ.action) (A₁ zeroRay)).range ≃ₗ[ℂ]
        (Representations.compactMultiplicityMap κ (ρ γ.action) (A₁ v)).range :=
    AlgebraicKnappSteinFamily.compactMultiplicity_rangeEquiv_of_compact_conjugation κ (ρ γ.action)
      (A₁ zeroRay) (A₁ v) (eI v) (fI v) (hI v)
  let V₀ (v : Ray) :
      IntertwiningMap (ρ γ.action) (ρ (Q v).coaction) ≃ₗ[ℂ]
        (Representations.compactMultiplicityMap κ (ρ γ.action) (A₁ zeroRay)).range := by
    letI : IsSemisimpleRepresentation (ρ (Std v none).coaction) :=
      originalCompactRealPointRepresentation_semisimple rank (Std v none).coaction
    exact (F.selected_detectingMultiplicityEquiv_of_adjacent v κ (ρ γ.action) none N Option.some
      (hfront v) (hlong v) (hreg v) (hinj γ τ hγ hocc hbound hstrip v) (Q v) ⟨Classical.choose (himage v)⟩).trans
        (U₀ v).symm
  letI : FiniteDimensional ℂ (IntertwiningMap (ρ γ.action) (ρ (Q zeroRay).coaction)) := by
    letI := γ.action
    letI := (Q zeroRay).coaction
    letI := hfin γ.dim γ.action γ.simple
    exact Module.Finite.equiv (restrictionHomEquiv κ hκ γ.action (Q zeroRay).coaction)
  letI : FiniteDimensional ℂ (Representations.compactMultiplicityMap κ (ρ γ.action) (A₁ zeroRay)).range :=
    Module.Finite.equiv (V₀ zeroRay)
  have hdim (v : Ray) : FiniteDimensional ℂ (γ.isotypic (Q v).coaction) ∧
      Module.finrank ℂ (γ.isotypic (Q v).coaction) = d₀ * γ.dim :=
    γ.isotypic_finite_finrank_of_multiplicityEquiv (Q v).coaction
      (compactCoordinateAlgebraicPointsSeparate rank)
      ((restrictionHomEquiv κ hκ γ.action (Q v).coaction).trans (V₀ v))
  have hm₀ := compactMultiplicityOne (Y t) (hY t)
  have hsigns := quotient_signs_of_detected_affine_family (r := r) δ γ hfamily
  have hsigns₀ := hsigns hm₀
  have hsigns₁ := hsigns₀ (fun v ↦ Std v none) hStd
  have hsignsQ := hsigns₁ Q hQ hlowest q hq
  obtain ⟨u', v', hp', hn'⟩ := hsignsQ B hB hpositive (d₀ * γ.dim) hdim
  exact ⟨γ, τ, ν, B zeroRay, hB zeroRay, hγ, hocc, hbound, hstrip, hν, hdiff, hout, u', v', hp', hn'⟩

end ClassicalFPP.SectionFour
