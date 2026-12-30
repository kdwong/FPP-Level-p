import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourAllOrderedIntertwiners
import ClassicalFPP.SectionFourTrivialLineDeformation
import ClassicalFPP.PrescribedMultiplicityOneQuotients
import ClassicalFPP.SectionFourEnlargedLanglandsQuotient
import ClassicalFPP.SectionFourDominantPlateauParameters

/-! The deformed Langlands quotient and the prescribed maps, simultaneously
for all associated flags which refine the weak order of the real parameter. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups CategoryTheory Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFour

set_option allowUnsafeReducibility true in
attribute [local irreducible] prescribedComplementaryStandardModule prescribedWallRelativeStandardModule
  prescribedWallRestrictionMap lemma47SplitStandardModule lemma47SplitInducingCoefficient OrdinaryInduction.NormalizedData.parameterFunctor
  PrescribedTwoLineLowestNormalization PrescribedEndLowestNormalization PrescribedPlaneLowestNormalization

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n p r m R l b : ℕ}

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin (r + 1))
    (k : Fin R → ℕ) (hk₂ : ∀ i, 2 ≤ k i)
    (H : HC.{0} (splitSymplecticPresentation m).pair) (hH : (ABPTV.inCoordinates (splitSymplecticPresentation m) H).IsIrreducible)
    (hHpos : ABPTV.IsUnitarizable (splitSymplecticPresentation m) H)
    (uH : H.obj.V) (huH : uH ≠ 0)
    (hscalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
      originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) H).coaction X uH = (((m + 1 : ℕ) : ℂ) * X.trace) • uH)
    (hlower : ∀ X : symmetricMatrices (Fin m), H.obj.lieAction
      ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) uH = 0)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (r + 1))) (η : Fin (r + 1) → ℤ)
    (hδ : (originalNativeCompactWeightData (r + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (r + 1) (fun i ↦ (η i : ℂ))))
    (e₀ : EnlargedCompactWeight.Coordinates R l b m ≃ Fin (r + 1))
    (hη : ∀ i, η i = (EnlargedCompactWeight.original ((m + 1 : ℕ) : ℤ) k).row (e₀.symm i))
    (S : Finset (Fin b)) (a : Fin b) (ha : a ∈ S) (t : Lemma47SplitBlock R l b → ℂ)
    (μ : Fin n → ℤ) (hμ : Antitone μ) (hp : IsUpperPlateau μ p)
    (hm : m = p - retainedNegativeCount μ p)
    (hlen : (positiveIndices μ).card - p + (r + 1) ≤ n)
    (hηshift : ∀ i : Fin (r + 1), μ ⟨(positiveIndices μ).card - p + i.val, by
      have := i.isLt; omega⟩ = η i +
        (((positiveIndices μ).card : ℤ) - (negativeIndices μ).card -
          (p - retainedNegativeCount μ p : ℕ)))
    (ℓ h : ℝ) (hℓ : 0 ≤ ℓ) (hgap : ℓ + 1 < h) (hmℓ : (m : ℝ) ≤ ℓ)
    (hmoving : ∀ i ∈ S, h ≤ (t (.inr (.inr i))).re)
    (hplane : ∀ i, |(t (.inl i)).re| + ((k i : ℝ) - 1) / 2 ≤ ℓ)
    (hsign : ∀ i, |(t (.inr (.inl i))).re| ≤ ℓ)
    (hfixed : ∀ i ∉ S, |(t (.inr (.inr i))).re| ≤ ℓ)
    (ht : ∀ i, conj (t i) = t i)

local notation "rank" => r + 1
local notation "P" => originalSymplecticCartanPair rank
local notation "D" => originalNativeCompactWeightData rank
local notation "zeroRay" => (⟨0, le_refl (0 : ℝ)⟩ : Set.Ici (0 : ℝ))
local notation "t₊" => plateauDominantParameters t
local notation "V₀" => (orderedPlateauStandard e S t k hk₂ (ABPTV.inCoordinates (splitSymplecticPresentation m) H))

set_option maxHeartbeats 2500000
set_option maxRecDepth 3200
set_option Elab.async false

include hH hHpos huH hscalar hlower hδ hη ha hμ hp hm hηshift
  hℓ hgap hmℓ hmoving hplane hsign hfixed ht

local notation "Ray" => Set.Ici (0 : ℝ)

/-- The family form of Proposition 4.10. The initial quotient with its
lowest type determines the quotient at every nonnegative parameter up
to isomorphism under the standard module. The same family admits the
normalized operators for every compatible ordering. -/
theorem proposition410_prescribed_family
    (hRelScalar : RelativeLowestScalarStatement)
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (Q₀ : Representations.{0} (P).pairCoordinates) (hQ₀ : Q₀.IsIrreducible)
    (hδ₀ : (D).IsLowest Q₀.coaction δ)
    (q₀ : V₀ ⟶ Q₀) (hq₀ : Function.Surjective (Representations.linearMap q₀)) :
    let hk : ∀ i, 0 < k i := fun i ↦ lt_of_lt_of_le (by decide) (hk₂ i)
    let F := orderedPlateauFlag e S t₊
    let X := fun v : Ray ↦ lemma47SplitStandardModule e F.grade F.positive F.injective
      (m + 1) k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H) (plateauTrivialLineParameters S t₊ (v.val : ℂ))
    ∃ (Q : Ray → Representations.{0} (P).pairCoordinates) (q : ∀ v, X v ⟶ Q v),
      Q zeroRay = Q₀ ∧ (∀ v, Function.Surjective (Representations.linearMap (q v))) ∧
      (∀ v, (Q v).IsIrreducible) ∧ (∀ v, HasFiniteMultiplicities (Q v).coaction) ∧
      (∀ v, (D).IsLowest (Q v).coaction δ) ∧
      (∀ v (Y : Representations.{0} (P).pairCoordinates) (π : X v ⟶ Y),
        Function.Surjective (Representations.linearMap π) → Y.IsIrreducible → δ.Occurs Y.coaction →
        ∃! f : Q v ≅ Y, q v ≫ f.hom = π) ∧
      HasOrderedIntertwiners e S t₊ k hk H δ Q ∧
      PrescribedTrivialLineSignConclusion δ Q η μ m p hlen := by
  intro hk F X
  obtain ⟨ord, href, s, hwalls⟩ := F.descending e S t ⟨a, ha⟩ k hk₂ ℓ h
    hℓ hgap hmℓ hmoving hplane hsign hfixed
  have hcap : η 0 ≤ (m + 1 : ℕ) := by
    rw [hη]
    rcases e₀.symm 0 with ((i | i) | ((i | i) | i)) <;>
      simp [EnlargedCompactWeight.row, EnlargedCompactWeight.original]
  have ht' := plateauDominantParameters_real t ht
  obtain ⟨Q, q, eq, hq, hQ, hf, hL, ⟨A⟩⟩ :=
    enlarged_langlands_family
      (hRelScalar := hRelScalar) (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) e F.grade F.positive F.injective S s href t₊ ht' k hk hk₂
      H hH hHpos uH huH hscalar hlower δ η hδ e₀ hη ord Q₀ hQ₀ hδ₀ q₀ hq₀
  have hs := plateauTrivialLine_algebraic_deformation_and_strip e F.grade F.positive F.injective S
    k hk₂ H hH hHpos uH huH hscalar hlower δ η hδ e₀ hη hcap a ha t₊
    μ hμ hp hm hlen hηshift s href hwalls Q hQ (fun v ↦ (hL v).1) A (hf zeroRay) ht'
  refine ⟨Q, q, eq, hq, hQ, hf, hL, ?_, ?_, hs⟩
  · intro v Y π hπ hY ho
    exact unique_iso_over_quotient (q v) π (hq v) <|
      Representations.exists_iso_of_irreducible_quotients_of_compact_multiplicity_one
        (q v) π (hq v) hπ (hQ v) hY (originalCompact_isLinearlyReductive _) δ.action (hL v).1 ho
        (lemma47_original_multiplicity e F.grade F.positive F.injective (m + 1) (Nat.succ_pos m)
          k hk H hH uH huH hscalar hlower δ η e₀ hη hδ
          (plateauTrivialLineParameters S t₊ (v.val : ℂ)))
  · exact enlarged_all_ordered_intertwiners
      (hRelScalar := hRelScalar) (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) e F.grade F.positive F.injective S t₊ ht' k hk hk₂
      H hH hHpos uH huH hscalar hlower δ η hδ e₀ hη ord Q hQ (fun v ↦ (hL v).1) q hq

/-- Proposition 4.10. Specify the Langlands quotient at zero by
its quotient map and lowest type. The standard module uses the
dominant representatives of the real parameters. No intertwiners,
wall orderings, or quotients at positive parameters are required. -/
theorem original_proposition410
    (hRelScalar : RelativeLowestScalarStatement)
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (Q₀ : Representations.{0} (P).pairCoordinates) (hQ₀ : Q₀.IsIrreducible)
    (hδ₀ : (D).IsLowest Q₀.coaction δ)
    (q₀ : V₀ ⟶ Q₀) (hq₀ : Function.Surjective (Representations.linearMap q₀)) :
    HasFiniteMultiplicities Q₀.coaction ∧
      PrescribedTrivialLineSignConclusion δ (fun _ ↦ Q₀) η μ m p hlen := by
  obtain ⟨Q, _, eq, _, _, hf, _, _, _, hs⟩ := proposition410_prescribed_family
    (hRelScalar := hRelScalar) (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) e k hk₂
    H hH hHpos uH huH hscalar hlower δ η hδ e₀ hη S a ha t μ hμ hp hm hlen hηshift
    ℓ h hℓ hgap hmℓ hmoving hplane hsign hfixed ht Q₀ hQ₀ hδ₀ q₀ hq₀
  subst Q₀
  exact ⟨hf zeroRay, hs⟩

/-- Existence form of Proposition 4.10, starting with the
specified lowest type of the enlarged standard representation. -/
theorem exists_proposition410_on_lowest
    (hRelScalar : RelativeLowestScalarStatement)
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (hl : (D).IsLowest (V₀).coaction δ) :
    ∃ (Q₀ : Representations.{0} (P).pairCoordinates) (q₀ : V₀ ⟶ Q₀),
      Function.Surjective (Representations.linearMap q₀) ∧ Q₀.IsIrreducible ∧
      (D).IsLowest Q₀.coaction δ ∧ HasFiniteMultiplicities Q₀.coaction ∧
      PrescribedTrivialLineSignConclusion δ (fun _ ↦ Q₀) η μ m p hlen := by
  let F := orderedPlateauFlag e S t₊
  have hk : ∀ i, 0 < k i := fun i ↦ lt_of_lt_of_le (by decide) (hk₂ i)
  obtain ⟨ord, href, s, _⟩ := F.descending e S t ⟨a, ha⟩ k hk₂ ℓ h
    hℓ hgap hmℓ hmoving hplane hsign hfixed
  obtain ⟨Q₀, q₀, hq₀, hQ₀, _, hδ₀⟩ := enlarged_initial_quotient
    (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) e F.grade F.positive
    F.injective S s href t₊ (plateauDominantParameters_real t ht) k hk hk₂
    H hH hHpos uH huH hscalar hlower δ ord hl
  exact ⟨Q₀, q₀, hq₀, hQ₀, hδ₀, original_proposition410
    (hRelScalar := hRelScalar) (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) e k hk₂ H hH hHpos uH huH hscalar hlower
    δ η hδ e₀ hη S a ha t μ hμ hp hm hlen hηshift ℓ h hℓ hgap hmℓ hmoving hplane hsign hfixed ht
    Q₀ hQ₀ hδ₀ q₀ hq₀⟩

end ClassicalFPP.SectionFour
