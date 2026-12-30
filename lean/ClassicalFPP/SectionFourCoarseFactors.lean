import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourCoarseSelectedWeights
import ClassicalFPP.SectionFourCoarseTwistLowest
import ClassicalFPP.SectionFourAdaptedLeviForm
import ClassicalFPP.SectionFourGradedProductSpectator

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
private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (coarseContentParabolic n μ hμ hc))
  (X : HC.{0} (splitSymplecticPresentation n).pair)
  (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))

local notation "s" => signContentGrading (signedContent μ)
local notation "Q" => coarseContentParabolic n μ hμ hc
local notation "Z" => I.selectedLevi h23
local notation "χ" => coarseDeterminantCharacter n (signedContent μ)
local notation "κ" => parabolicCharacterWeight C (χ)
local notation "T" => pairCharacterTwist χ (Z).inducing
local notation "ζ" => coarseContentTwistedWeight n μ hμ hc C
local notation "θ" => characterTwistLeviType (χ).value (Z).lowestType
local notation "p" => (contentLevelIndexSet s 1).card
local notation "q" => (contentLevelIndexSet s (-1)).card
local notation "r" => (contentLocalComplementSet s 1).card
local notation "Axes" => contentLocalProductAxes s 1 zero_lt_one
local notation "c₁" => s ∘ (Axes).symm ∘ Sum.inl
local notation "c₂" => s ∘ (Axes).symm ∘ Sum.inr
local notation "A₂" => compactLeviCoordinateAlgebra r (c₂)

/-- The actual Hermitian tensor factors of the determinant-twisted
coarse selected Levi representation, with its original invariant form. -/
abbrev CoarseSelectedLeviFactors :=
  LeviTensorFactors s (Axes)
    (fun i j hij ↦ contentLocalProductAxes_abs_disjoint s 1 zero_lt_one i j (congrArg abs hij))
    ((Q).leviPairConjugation C.realAdjoint) (T)

local notation "Factors" => CoarseSelectedLeviFactors n μ hμ hc C X I h23

/-- The supplied Theorem 2.3 and the unitary integral determinant twist
provide the nondegenerate form on the actual coarse selected module. -/
theorem coarseSelectedLevi_exists_twisted_form
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation n) X) (hH : H.Nondegenerate) :
    ∃ b : (T).InvariantHermitianForm ((Q).leviPairConjugation C.realAdjoint),
      b.toForm.Nondegenerate := by
  obtain ⟨b, hb⟩ := (ABPTV.BottomLayerInput.selectedLevi_hermiticity I h23).mp ⟨H, hH⟩
  exact ⟨pairCharacterTwistForm χ _ (coarseDeterminant_unitary n μ hμ hc C.realAdjoint)
    (Z).inducing b, hb⟩

/-- The actual merged unitary factor and its zero-content spectator
exist with their rational tensor isomorphism and exact product form. -/
theorem coarseSelectedLevi_factors_exist
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation n) X) (hH : H.Nondegenerate) : Nonempty (Factors) := by
  obtain ⟨b, hb⟩ := coarseSelectedLevi_exists_twisted_form n μ hμ hc C X I h23 H hH
  exact originalAdaptedLevi_factors_exist μ hμ s (signContentGrading_ne_zero _ hc)
    (originalCoarseContentGrading_adapted n μ hμ) (Axes) _
    (contentLocalProductAxes_abs_disjoint s 1 zero_lt_one) C.realAdjoint (T)
    (pairCharacterTwist_irreducible χ (Z).inducing (Z).irreducible)
    (pairCharacterTwist_hasFiniteMultiplicities χ (Z).inducing ((Z).inducing.admissible (Z).harishChandra)) b hb

/-- The determinant twist takes the prescribed lowest compact type to a lowest type. -/
theorem coarseSelectedLevi_twisted_lowest
    (hI : I.weight = originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) :
    C.IsLeviLowest (T) (θ) (ζ μ) := by
  let wμ : C.Weight := originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))
  have hzero : wμ - I.weight = 0 := sub_eq_zero.mpr hI.symm
  have he : ζ μ = (Z).lowestWeight + κ :=
    (coarseContentTwistedWeight_shift n μ hμ hc C (Z) μ).trans (by rw [hzero, add_zero])
  rw [he]
  exact (coarseContentTwist_lowest_iff n μ hμ hc C (Z).inducing
    (Z).irreducible (Z).lowestType (Z).lowestWeight).mpr (Z).lowest

/-- The prescribed full-Levi lowest type supplies the occurring
spectator type and its exact restricted highest vector. -/
theorem coarseSelectedLevi_prescribed_spectator
    (hI : I.weight = originalNativeCompactWeight n (fun i ↦ (μ i : ℂ))) (S : Factors) :
    ∃ (σ : CompactType A₂), σ.Occurs S.W.coaction ∧
      ∃ w : Fin σ.dim → ℂ,
        OriginalNativeMatrixHighestVector (c₂) σ.action
          (fun i ↦ originalNativeCompactWeightCoordinates n
            (coarseContentTwistedWeight n μ hμ hc C μ) ((Axes).symm (.inr i))) w := by
  have hlow := coarseSelectedLevi_twisted_lowest n μ hμ hc C X I h23 hI
  obtain ⟨_, σ, _, _, hσ, _, w, hw⟩ :=
    originalAdaptedLocal_prescribed_spectator n μ hμ s (signContentGrading_ne_zero _ hc)
      (originalCoarseContentGrading_adapted n μ hμ) C 1 zero_lt_one
      (compactLeviRealPointHom (p + q) (c₁)) (compactLeviRealPointHom r (c₂))
      (compactLeviRealPointHom_separating (p + q) (c₁))
      (compactLeviRealPointHom_separating r (c₂))
      S.Y.coaction S.W.coaction (T).coaction S.E S.E_bijective (θ) (ζ μ) hlow.2.1 hlow.1
  exact ⟨σ, hσ, w, hw⟩

end ClassicalFPP.SectionFour
