import ClassicalFPP.SectionFourContentTransformSelectedSpectralGap
import ClassicalFPP.SectionFourContentTransformUnitaryNormalization
import ClassicalFPP.SectionFourContentTransformNoWitness
import ClassicalFPP.SectionFourContentChainUnitaryFundamental

/-! Genuine unitary realizations of an actual chosen signed-level factor. -/

noncomputable section
open CategoryTheory Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
open scoped ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The usual unitary correspondence on the actual chosen factor, including
its selected representation and exact prescribed compact lowest weight.
Signature theorems are supplied at their stated scope; occurrence,
positivity and spectral comparisons are not fields of this structure. -/
structure ContentLevelUnitaryRealization {n : ℕ} (c : Fin n → ℝ)
    (a : ℝ) (ha : 0 < a) (μ : Fin n → ℤ)
    (Y : GKModule.{0} (originalGradedLeviPair
      ((contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card)
      (c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inl))) where
  unitary : UnitarySignatureContext (originalGradedLeviPair
    ((contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card)
    (c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inl))
    (contentLevelIndexSet c a).card (contentLevelIndexSet c (-a)).card
  conjugation_eq : unitary.conjugation = originalGradedLeviPairConjugation
    ((contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card)
    (c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inl)
  standard : (contentLocalNativeUnitaryMatrixCoordinates c a ha unitary conjugation_eq).IsStandard
  theorem31 : unitary.Theorem31Statement
  theorem32 : unitary.Theorem32Statement
  datum : UnitaryBlockDatum (contentLevelIndexSet c a).card (contentLevelIndexSet c (-a)).card
  valid : datum.IsValid
  local_weight : contentLocalTwistedWeight c a μ = datum.lowestWeight
  iso : unitary.representation datum ≅ Y

/-- An actual axis of the chosen signed level supplies a block of every
genuine realization, without an independent nonemptiness premise. -/
theorem ContentLevelUnitaryRealization.block_nonempty {n : ℕ}
    {c : Fin n → ℝ} {a : ℝ} {ha : 0 < a} {μ : Fin n → ℤ}
    {Y : GKModule.{0} (originalGradedLeviPair
      ((contentLevelIndexSet c a).card + (contentLevelIndexSet c (-a)).card)
      (c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inl))}
    (R : ContentLevelUnitaryRealization c a ha μ Y) (x : Fin n) (hx : |c x| = a) :
    Nonempty (Fin R.datum.length) := by
  rcases contentLevelIndex_cover c a x hx with ⟨i, _⟩ | ⟨j, _⟩
  · exact ⟨R.datum.topBlock i⟩
  · exact ⟨R.datum.bottomBlock j⟩

section Classification

attribute [local instance] LieRing.ofAssociativeRing
variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "m" => p + q
local notation "t" => c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inl
local notation "P" => originalGradedLeviPair m t
local notation "Γ" => originalGradedLeviPairConjugation m t

/-- The standard unitary-group interpretation and the prescribed-lowest-type
form of the block parametrization. For an irreducible Hermitian module of
real infinitesimal character, the datum is selected using the given
lowest type. See Wong, Proposition 4.5 and Definition 4.7, with the
lowest-type Langlands correspondence of Theorem 2.1. -/
structure ContentLevelUnitaryClassification where
  unitary : UnitarySignatureContext P p q
  conjugation_eq : unitary.conjugation = Γ
  standard : (contentLocalNativeUnitaryMatrixCoordinates c a ha unitary conjugation_eq).IsStandard
  classify :
    ∀ (Y : GKModule.{0} P), Y.IsHarishChandra → Y.IsIrreducible →
      (∃ H : Y.InvariantHermitianForm Γ, H.toForm.Nondegenerate) →
      (∃ (π : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin m) (Fin m) ℂ)) →ₐ[ℂ]
            UniversalEnvelopingAlgebra ℂ (matrixDiagonalLie m)) (row : Fin m → ℝ),
        IsMatrixLowerCartanProjection m π ∧
        HasInfinitesimalCharacter (Y.action.comp (contentLocalNativeFactorLieEquiv c a ha).symm.toLieHom)
          (matrixShiftedCartanCharacter m π (fun i ↦ (row i : ℂ)))) →
      ∀ ν, unitary.IsLowestOnModule Y ν →
        ∃ d : UnitaryBlockDatum p q, d.IsValid ∧ ν = d.lowestWeight ∧ Nonempty (unitary.representation d ≅ Y)

/-- The external results for the standard unitary pair, in its native
coordinate realization on a signed content level. -/
structure ContentLevelUnitaryTheorems : Prop where
  classification : Nonempty (ContentLevelUnitaryClassification c a ha)
  signatures₁ : StandardUnitaryTheorem31Statement («p» := p) («q» := q) P
  signatures₂ : StandardUnitaryTheorem32Statement («p» := p) («q» := q) P

include ha in
/-- The folded compact weight of an antitone original row is dominant
integral on both factors. The reversed enumeration and the contragredient
sign on the negative axes preserve dominance. -/
theorem contentLocalTwistedWeight_dominantIntegral (μ : Fin n → ℤ) (hμ : Antitone μ) :
    (contentLocalTwistedWeight c a μ).IsDominantIntegral := by
  refine ⟨?_, ?_, fun _ ↦ ⟨_, rfl⟩, fun _ ↦ ⟨_, rfl⟩⟩
  · intro i j hij
    unfold contentLocalTwistedWeight
    dsimp
    rw [symplecticRadicalWeightCoefficient_positive_level c a ha _ (contentLevelIndex_level c a i),
      symplecticRadicalWeightCoefficient_positive_level c a ha _ (contentLevelIndex_level c a j)]
    have he := hμ ((contentLevelIndex c a).monotone hij)
    apply Int.cast_le.mpr
    omega
  · intro i j hij
    unfold contentLocalTwistedWeight
    dsimp
    rw [symplecticRadicalWeightCoefficient_negative_level c a ha _ (contentNegativeLevelIndex_level c a i),
      symplecticRadicalWeightCoefficient_negative_level c a ha _ (contentNegativeLevelIndex_level c a j)]
    have he := hμ ((contentLevelIndex c (-a)).monotone (Fin.rev_le_rev.mpr hij))
    have he' : μ (contentNegativeLevelIndex c a i) ≤ μ (contentNegativeLevelIndex c a j) := he
    apply Int.cast_le.mpr
    omega

end Classification

set_option backward.isDefEq.respectTransparency false in
/-- Apply the unitary block parametrization to the actual selected
factor and its prescribed lowest compact type. The existence of the
factor, its Hermitian form, its exact real character and the chosen
lowest type are all independent of the classification. -/
theorem contentLevelUnitaryRealization_of_classification
    (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
    (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x) (hs : F ∘ signedContent μ ≠ 0)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (X : HarishChandraAction (originalSymplecticCartanPair n) V)
    (bottomInput : BottomLayerInput (contentTransformBottomLayerCartan n μ hμ F hmono hodd hs) X)
    (h23 : Theorem23Statement (originalSymplecticCartanPair n)) (a : ℝ) (ha : 0 < a)
    (hI : BottomLayerInput.weight (C := contentTransformBottomLayerCartan n μ hμ F hmono hodd hs)
      (X := X) bottomInput = originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))
    (Λ : Module.Dual ℂ (originalNativeFullCartan n))
    (hχ : X.HasInfinitesimalCharacter ((contentTransformParabolic n μ hμ F hmono hodd hs).C.centralCharacter Λ))
    (hΛ : ∀ i, ((originalNativeFullWeightBasis n).repr Λ i).im = 0)
    (S : ContentTransformSelectedLeviFactors n μ hμ F hmono hodd hs
      (contentTransformBottomLayerCartan n μ hμ F hmono hodd hs) X bottomInput h23 a ha)
    (hU : ContentLevelUnitaryTheorems (F ∘ signedContent μ) a ha) :
    Nonempty (ContentLevelUnitaryRealization (F ∘ signedContent μ) a ha μ S.Y) := by
  let c := F ∘ signedContent μ
  let p := (contentLevelIndexSet c a).card
  let q := (contentLevelIndexSet c (-a)).card
  let t := c ∘ (contentLocalProductAxes c a ha).symm ∘ Sum.inl
  obtain ⟨U⟩ := hU.classification
  let M := contentLocalNativeUnitaryMatrixCoordinates c a ha U.unitary U.conjugation_eq
  have hl := contentTransformSelectedLevi_prescribed_unitary_lowest
    n μ hμ F hmono hodd hs (contentTransformBottomLayerCartan n μ hμ F hmono hodd hs)
    X bottomInput h23 a ha hI S U.unitary
    (fun ν hν ↦ by
      rw [← contentLocalNativeUnitaryMatrixCoordinates_compact c a ha U.unitary U.conjugation_eq]
      exact U.standard.1.1 ν hν)
    (contentLocalTwistedWeight_dominantIntegral c a ha μ hμ)
  have hY := contentTransformSelectedFactor_real_matrix_character
    n μ hμ F hmono hodd hs a ha X bottomInput h23 Λ hχ hΛ S
  obtain ⟨π, row, hπ, hχY, _⟩ := hY
  have hH := GKModule.InvariantHermitianForm.pair_nondegenerate_of_irreducible
    (compactLeviRealPointHom (p + q) t) (compactLeviRealPointHom_separating (p + q) t)
    (fun k ↦ compactLeviRealPointHom_fixed (p + q) t k) S.HY S.Y_irreducible S.HY_ne_zero
  obtain ⟨d, hd, hweight, ⟨e⟩⟩ := U.classify S.Y S.Y_harishChandra S.Y_irreducible
    ⟨S.HY, hH⟩ ⟨π, row, hπ, hχY⟩ _ hl
  exact ⟨⟨U.unitary, U.conjugation_eq, U.standard,
    hU.signatures₁ U.unitary M U.standard, hU.signatures₂ U.unitary M U.standard,
    d, hd, hweight, e⟩⟩

end ClassicalFPP.SectionFour
