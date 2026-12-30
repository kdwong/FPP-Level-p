import AlgebraicFPP.Symplectic.TwistedOccurrence
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourCoarseFactors
import ClassicalFPP.SectionFourOriginalUnitaryPositivity
import ClassicalFPP.SectionFourFactorFormNormalization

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
local notation "p" => (contentLevelIndexSet s 1).card
local notation "q" => (contentLevelIndexSet s (-1)).card
local notation "r" => (contentLocalComplementSet s 1).card
local notation "Axes" => contentLocalProductAxes s 1 zero_lt_one
local notation "c₁" => s ∘ (Axes).symm ∘ Sum.inl
local notation "c₂" => s ∘ (Axes).symm ∘ Sum.inr
local notation "A₂" => compactLeviCoordinateAlgebra r (c₂)

local notation "D" => originalNativeCompactWeightData n
local notation "Bfull" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n s
local notation "A₁" => compactLeviCoordinateAlgebra (p + q) (c₁)
local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "Φ" => contentLocalProductComplexHopfEquiv s 1 zero_lt_one
local notation "ζ" => coarseContentTwistedWeight n μ hμ hc C
local notation "Factors" => CoarseSelectedLeviFactors n μ hμ hc C X I h23

/-- Ambient positivity determines one common real normalization on every
dominant lowest isotypic space of the actual coarse determinant twist. -/
theorem coarse_twisted_lowest_isotypics_positive_scale
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation n) X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation n) (D) X, v ≠ 0 → 0 < (H.toForm v v).re)
    (b : (T).InvariantHermitianForm ((Q).leviPairConjugation C.realAdjoint))
    (hb : b.toForm.Nondegenerate) :
    ∃ scale : ℝ, scale ≠ 0 ∧ ∀ (ν : Fin n → ℤ), Antitone ν →
      ∀ τ : LeviCompactType (Bfull), C.IsLeviLowest (T) τ (ζ ν) →
      ∀ v ∈ τ.isotypic (T).coaction, v ≠ 0 → 0 < (((scale : ℂ) • b.toForm) v v).re := by
  let b₀ := pairCharacterUntwistForm χ ((Q).leviPairConjugation C.realAdjoint)
    (coarseDeterminant_unitary n μ hμ hc C.realAdjoint) (Z).inducing b
  obtain ⟨scale, hr, hp⟩ := selectedLevi_lowest_isotypics_positive_scale I h23 H hH hpos b₀ hb
  refine ⟨scale, hr, ?_⟩
  intro ν hν τ hlow v hv hne
  let wν : C.Weight := originalNativeCompactWeight n (fun i ↦ (ν i : ℂ))
  let σ := characterTwistLeviType (χ).value⁻¹ τ
  have hcancel : characterTwistLeviType (χ).value σ = τ :=
    characterTwistLeviType_cancel (χ).value τ
  have he : ζ ν = ((Z).lowestWeight + (wν - I.weight)) + κ := by
    change wν - C.noncompactShift + κ = _
    exact ((congrArg (fun η : C.Weight ↦ (Z).lowestWeight + (wν - η) + κ)
      (Z).weight_shift).trans (by abel)).symm
  have hlow' := Eq.mp (congrArg (fun η : C.Weight ↦ C.IsLeviLowest (T) τ η) he) hlow
  have hlowσ := (coarseContentTwist_lowest_iff n μ hμ hc C (Z).inducing (Z).irreducible
    σ ((Z).lowestWeight + (wν - I.weight))).mp
      (Eq.mpr (congrArg (fun θ : LeviCompactType (Bfull) ↦
        C.IsLeviLowest (T) θ (((Z).lowestWeight + (wν - I.weight)) + κ)) hcancel) hlow')
  have hw : ((Z).lowestWeight + (wν - I.weight)) + C.noncompactShift = wν :=
    (add_right_comm _ _ _).trans
      ((congrArg (fun ξ : C.Weight ↦ ξ + (wν - I.weight)) (Z).weight_shift.symm).trans (by abel))
  have hvσ : v ∈ σ.isotypic (Z).inducing.coaction := by
    have hv' := Eq.mpr (congrArg (fun θ : LeviCompactType (Bfull) ↦
      v ∈ θ.isotypic (T).coaction) hcancel) hv
    exact Eq.mp (congrArg (fun S : Submodule ℂ (Z).inducing.V ↦ v ∈ S)
      (pairTwistLeviType_isotypic (χ) σ (Z).inducing)) hv'
  have hdom : C.compactDominant wν := originalCompactDominant_of_antitone_anyParabolic n C ν hν
  exact hp σ _ hlowσ (Eq.mpr (congrArg C.compactDominant hw) hdom) v hvσ hne

/-- The actual tensor isomorphism sends full factor-isotypic vectors
into the corresponding original compact-Levi isotypic space. -/
theorem coarseSelectedLevi_product_tmul_mem
    (S : Factors) (τ : CompactType A₁) (σ : CompactType A₂)
    (θ : CompactType (A₁ ⊗[ℝ] A₂)) (hθ : IsRationalProductCompactType τ σ θ)
    {y : S.Y.V} {w : S.W.V} (hy : y ∈ τ.isotypic S.Y.coaction)
    (hw : w ∈ σ.isotypic S.W.coaction) :
    S.E (y ⊗ₜ[ℂ] w) ∈ (originalContentLocalProductLeviType s 1 zero_lt_one θ).isotypic (T).coaction := by
  let δ := corestrictRationalComodule («C» := Bfull) («D» := Bprod)
    (Φ).toBialgHom.toCoalgHom (T).coaction
  obtain ⟨F, hF⟩ := hθ
  have ht := tmul_mem_rational_isotypic_product
    (compactLeviRealPointHom (p + q) (c₁)) (compactLeviRealPointHom r (c₂))
    (compactLeviRealPointHom_separating (p + q) (c₁))
    (compactLeviRealPointHom_separating r (c₂)) τ σ θ F hF S.Y.coaction S.W.coaction hy hw
  have hm := rationalCompactType_isotypic_map_le
    (productRationalTensor S.Y.coaction S.W.coaction) δ S.E θ ⟨y ⊗ₜ[ℂ] w, ht, rfl⟩
  have hi := compactType_isotypic_corestrict_eq (Φ).symm.toBialgHom.toCoalgHom
    (Φ).symm.injective θ δ
  rw [corestrictRationalComodule_equiv_cancel] at hi
  exact Eq.mpr (congrArg (fun R : Submodule ℂ (T).V ↦ S.E (y ⊗ₜ[ℂ] w) ∈ R) hi) hm

end ClassicalFPP.SectionFour
