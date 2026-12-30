import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourContentTransformSelectedWeights
import ClassicalFPP.SectionFourAdaptedLeviForm
import ClassicalFPP.SectionFourGradedProductSpectator

/-! Actual factors and the prescribed spectator at one transformed content level. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate
open scoped ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)
local notation "c" => F ∘ signedContent μ
local notation "Q" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "χ" => originalGradedCommonDeterminantCharacter n c

/-- The common determinant product is unitary for the actual transformed
parabolic and the original real form of Theorem 2.3. -/
theorem contentTransformCommonDeterminant_unitary
    (hreal : (originalSymplecticCartanPair n).AdjointDefinedOverReal) :
    (χ).IsUnitary ((Q).leviPairConjugation hreal) := by
  have hcoordinate (x : ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) :
      ((Q).compactLeviCoordinateConjugation hreal).equiv x =
        (CoordinateConjugation.complexification (compactLeviCoordinateAlgebra n c)).equiv x := by
    obtain ⟨y, rfl⟩ := (Q).restriction_surjective x
    rw [(Q).compactLeviCoordinateConjugation_apply hreal]
    exact compactLeviComplexRestriction_conjugation n c y
  apply finitePairCharacterProduct_unitary
  intro a ha
  apply originalContentLeviDeterminant_unitary n c a (Finset.mem_filter.mp ha).2
  · intro Y
    apply Subtype.ext
    rfl
  · exact hcoordinate

variable (C : BottomLayerCartan (originalNativeCompactWeightData n)
  (contentTransformParabolic n μ hμ F hmono hodd hs))
  (X : HC.{0} (splitSymplecticPresentation n).pair)
  (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))
  (a : ℝ) (ha : 0 < a)
local notation "Z" => I.selectedLevi h23
local notation "κ" => parabolicCharacterWeight C (χ)
local notation "T" => pairCharacterTwist χ (Z).inducing
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "r" => (contentLocalComplementSet c a).card
local notation "Axes" => contentLocalProductAxes c a ha
local notation "c₁" => c ∘ (Axes).symm ∘ Sum.inl
local notation "c₂" => c ∘ (Axes).symm ∘ Sum.inr
local notation "A₂" => compactLeviCoordinateAlgebra r (c₂)

/-- The actual selected signed-level factor and its entire complement. -/
abbrev ContentTransformSelectedLeviFactors :=
  LeviTensorFactors c (Axes)
    (fun i j hij ↦ contentLocalProductAxes_abs_disjoint c a ha i j (congrArg abs hij))
    ((Q).leviPairConjugation C.realAdjoint) (T)
local notation "Factors" => ContentTransformSelectedLeviFactors n μ hμ F hmono hodd hs C X I h23 a ha

theorem contentTransformSelectedLevi_exists_twisted_form
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation n) X) (hH : H.Nondegenerate) :
    ∃ b : (T).InvariantHermitianForm ((Q).leviPairConjugation C.realAdjoint),
      b.toForm.Nondegenerate := by
  obtain ⟨b, hb⟩ := (ABPTV.BottomLayerInput.selectedLevi_hermiticity I h23).mp ⟨H, hH⟩
  exact ⟨pairCharacterTwistForm χ _
    (contentTransformCommonDeterminant_unitary n μ hμ F hmono hodd hs C.realAdjoint)
    (Z).inducing b, hb⟩

theorem contentTransformSelectedLevi_factors_exist
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation n) X) (hH : H.Nondegenerate) : Nonempty (Factors) := by
  obtain ⟨b, hb⟩ := contentTransformSelectedLevi_exists_twisted_form n μ hμ F hmono hodd hs
    C X I h23 H hH
  exact originalAdaptedLevi_factors_exist μ hμ c hs
    (originalContentTransform_adapted n μ hμ F hmono hodd) (Axes) _
    (contentLocalProductAxes_abs_disjoint c a ha) C.realAdjoint (T)
    (pairCharacterTwist_irreducible χ (Z).inducing (Z).irreducible)
    (pairCharacterTwist_hasFiniteMultiplicities χ (Z).inducing ((Z).inducing.admissible (Z).harishChandra)) b hb

/-- The fixed spectator comes from the prescribed full-Levi lowest type;
both its occurrence and its precise highest vector are conclusions. -/
theorem contentTransformSelectedLevi_prescribed_spectator
    (hI : I.weight = originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) (S : Factors) :
    ∃ σ : CompactType A₂, σ.Occurs S.W.coaction ∧
      ∃ w : Fin σ.dim → ℂ,
        OriginalNativeMatrixHighestVector (c₂) σ.action
          (fun i ↦ originalNativeCompactWeightCoordinates n
            (contentTransformTwistedWeight n μ hμ F hmono hodd hs C μ)
              ((Axes).symm (.inr i))) w := by
  let θ := characterTwistLeviType (χ).value (Z).lowestType
  have hlow := (contentTransformCommonTwist_lowest_iff n μ hμ F hmono hodd hs C
    (Z).inducing (Z).irreducible (Z).lowestType (Z).lowestWeight).mpr (Z).lowest
  let wμ : C.Weight := originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
  have hshift : wμ = (Z).lowestWeight + C.noncompactShift := hI.symm.trans (Z).weight_shift
  have hz : (Z).lowestWeight = wμ - C.noncompactShift := eq_sub_iff_add_eq.mpr hshift.symm
  have he : contentTransformTwistedWeight n μ hμ F hmono hodd hs C μ = (Z).lowestWeight + κ := by
    change wμ - C.noncompactShift + κ = _
    rw [hz]
  have hh : C.IsLeviHighestWeight θ
      (contentTransformTwistedWeight n μ hμ F hmono hodd hs C μ) :=
    Eq.mpr (congrArg (fun ξ : C.Weight ↦ C.IsLeviHighestWeight θ ξ) he) hlow.2.1
  obtain ⟨τ, σ, _, _, hσ, _, w, hw⟩ := originalAdaptedLocal_prescribed_spectator n μ hμ c hs
    (originalContentTransform_adapted n μ hμ F hmono hodd) C a ha
    (compactLeviRealPointHom (p + q) (c₁)) (compactLeviRealPointHom r (c₂))
    (compactLeviRealPointHom_separating (p + q) (c₁))
    (compactLeviRealPointHom_separating r (c₂)) S.Y.coaction S.W.coaction (T).coaction
    S.E S.E_bijective θ (contentTransformTwistedWeight n μ hμ F hmono hodd hs C μ) hh hlow.1
  exact ⟨σ, hσ, w, hw⟩

end ClassicalFPP.SectionFour
