import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourParabolicTwistPositivity
import ClassicalFPP.SectionFourContentTransformFactors
import ClassicalFPP.SectionFourOriginalCompactTypes

/-! Ambient positivity on the actual transformed selected Levi and its product types. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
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
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x) (hs : F ∘ signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (contentTransformParabolic n μ hμ F hmono hodd hs))
  (X : HC.{0} (splitSymplecticPresentation n).pair) (I : ABPTV.BottomLayerInput C X)
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair n))
local notation "c" => F ∘ signedContent μ
local notation "Q" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "Z" => I.selectedLevi h23
local notation "χ" => originalGradedCommonDeterminantCharacter n c
local notation "κ" => parabolicCharacterWeight C (χ)
local notation "T" => pairCharacterTwist χ (Z).inducing
local notation "ζ" => contentTransformTwistedWeight n μ hμ F hmono hodd hs C
local notation "Bfull" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c

/-- One real normalization is positive on every dominant lowest type of
the actual common determinant twist. Unitarity and minimum preservation
are proved for this transformed parabolic. -/
theorem contentTransform_twisted_lowest_positive_scale
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation n) X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation n) (originalNativeCompactWeightData n) X,
      v ≠ 0 → 0 < (H.toForm v v).re)
    (b : (T).InvariantHermitianForm ((Q).leviPairConjugation C.realAdjoint))
    (hb : b.toForm.Nondegenerate) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ (ν : Fin n → ℤ), Antitone ν →
      ∀ τ : LeviCompactType (Bfull), C.IsLeviLowest (T) τ (ζ ν) →
      ∀ v ∈ τ.isotypic (T).coaction, v ≠ 0 → 0 < (((r : ℂ) • b.toForm) v v).re := by
  obtain ⟨r, hr, hp⟩ := selectedLevi_characterTwist_lowest_positive_scale I h23 (χ)
    (contentTransformCommonDeterminant_unitary n μ hμ F hmono hodd hs C.realAdjoint)
    (contentTransformCommonTwist_lowest_iff n μ hμ F hmono hodd hs C (Z).inducing (Z).irreducible)
    H hH hpos b hb
  refine ⟨r, hr, ?_⟩
  intro ν hν τ hlow v hv hne
  let wν : C.Weight := originalNativeCompactWeight n (fun i ↦ (ν i : ℂ))
  have he : ζ ν - κ + C.noncompactShift = wν := by
    change (wν - C.noncompactShift + κ) - κ + C.noncompactShift = wν
    abel
  have hdom : C.compactDominant wν := originalCompactDominant_of_antitone_anyParabolic n C ν hν
  exact hp τ (ζ ν) hlow (Eq.mpr (congrArg C.compactDominant he) hdom) v hv hne

variable (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "r" => (contentLocalComplementSet c a).card
local notation "Axes" => contentLocalProductAxes c a ha
local notation "c₁" => c ∘ (Axes).symm ∘ Sum.inl
local notation "c₂" => c ∘ (Axes).symm ∘ Sum.inr
local notation "A₁" => compactLeviCoordinateAlgebra (p + q) (c₁)
local notation "A₂" => compactLeviCoordinateAlgebra r (c₂)
local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "hsep" => fun i j hij ↦ contentLocalProductAxes_abs_disjoint c a ha i j (congrArg abs hij)
local notation "Φ" => compactLeviProductComplexHopfEquiv c (Axes) (hsep)

/-- The actual tensor map sends the complete product-isotypic vectors
to the corresponding original compact-Levi isotypic space. -/
theorem contentTransformSelectedLevi_product_tmul_mem
    (S : ContentTransformSelectedLeviFactors n μ hμ F hmono hodd hs C X I h23 a ha)
    (τ : CompactType A₁) (σ : CompactType A₂) (θ : CompactType (A₁ ⊗[ℝ] A₂))
    (hθ : IsRationalProductCompactType τ σ θ)
    {y : S.Y.V} {w : S.W.V} (hy : y ∈ τ.isotypic S.Y.coaction) (hw : w ∈ σ.isotypic S.W.coaction) :
    S.E (y ⊗ₜ[ℂ] w) ∈ (originalContentLocalProductLeviType c a ha θ).isotypic (T).coaction := by
  let δ := corestrictRationalComodule («C» := Bfull) («D» := Bprod)
    (Φ).toBialgHom.toCoalgHom (T).coaction
  obtain ⟨f, hf⟩ := hθ
  have ht := tmul_mem_rational_isotypic_product
    (compactLeviRealPointHom (p + q) (c₁)) (compactLeviRealPointHom r (c₂))
    (compactLeviRealPointHom_separating (p + q) (c₁)) (compactLeviRealPointHom_separating r (c₂))
    τ σ θ f hf S.Y.coaction S.W.coaction hy hw
  have hm := rationalCompactType_isotypic_map_le
    (productRationalTensor S.Y.coaction S.W.coaction) δ S.E θ ⟨y ⊗ₜ[ℂ] w, ht, rfl⟩
  have hi := compactType_isotypic_corestrict_eq (Φ).symm.toBialgHom.toCoalgHom (Φ).symm.injective θ δ
  rw [corestrictRationalComodule_equiv_cancel] at hi
  exact Eq.mpr (congrArg (fun R : Submodule ℂ (T).V ↦ S.E (y ⊗ₜ[ℂ] w) ∈ R) hi) hm

end ClassicalFPP.SectionFour
