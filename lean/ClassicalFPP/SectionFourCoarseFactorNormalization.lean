import ClassicalFPP.SectionFourCoarsePositivity

/-! A common sign normalization for all dominant lowest product types. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate
open scoped ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (coarseContentParabolic n μ hμ hc))
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (X : HarishChandraAction (originalSymplecticCartanPair n) V)
  (I : BottomLayerInput C X) (h23 : Theorem23Statement (originalSymplecticCartanPair n))

local notation "s" => signContentGrading (signedContent μ)
local notation "Q" => coarseContentParabolic n μ hμ hc
local notation "Z" => I.selectedLevi h23
local notation "χ" => coarseDeterminantCharacter n (signedContent μ)
local notation "T" => pairCharacterTwist χ (Z).inducing
local notation "p" => (contentLevelIndexSet s 1).card
local notation "q" => (contentLevelIndexSet s (-1)).card
local notation "r" => (contentLocalComplementSet s 1).card
local notation "Axes" => contentLocalProductAxes s 1 zero_lt_one
local notation "c₁" => s ∘ (Axes).symm ∘ Sum.inl
local notation "c₂" => s ∘ (Axes).symm ∘ Sum.inr
local notation "A₁" => compactLeviCoordinateAlgebra (p + q) (c₁)
local notation "A₂" => compactLeviCoordinateAlgebra r (c₂)
local notation "Bfull" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n s
local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "Φ" => contentLocalProductComplexHopfEquiv s 1 zero_lt_one
local notation "ζ" => coarseContentTwistedWeight n μ hμ hc C
local notation "Factors" => CoarseSelectedLeviFactors n μ hμ hc C X I h23

set_option allowUnsafeReducibility true in
attribute [local reducible] LeviTensorFactors.realScale

/-- One reciprocal sign normalization makes the first factor positive
on every dominant lowest product type with the fixed spectator type. -/
theorem coarseFactors_normalize_lowest_products
    (H : X.InvariantHermitianForm) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ X.firstNoncompactLevel (originalNativeCompactWeightData n),
      v ≠ 0 → 0 < (H.toForm v v).re)
    (S : Factors) (σ : CompactType A₂) (hσ : σ.Occurs S.W.coaction) :
    ∃ ε : ℝ, ∃ hε : ε ≠ 0, (ε = 1 ∨ ε = -1) ∧
      ∀ (ν : Fin n → ℤ), Antitone ν →
      ∀ (τ : CompactType A₁) (θ : CompactType (A₁ ⊗[ℝ] A₂)),
        IsRationalProductCompactType τ σ θ →
        C.IsLeviLowest (T) (originalContentLocalProductLeviType s 1 zero_lt_one θ) (ζ ν) →
        ∀ y ∈ τ.isotypic S.Y.coaction, y ≠ 0 →
          0 < ((S.realScale ε hε).HY.toForm y y).re := by
  letI := productRationalTensor S.Y.coaction S.W.coaction
  letI := corestrictRationalComodule («C» := Bfull) («D» := Bprod)
    (Φ).toBialgHom.toCoalgHom (T).coaction
  refine Exists.elim (coarse_twisted_lowest_isotypics_positive_scale
    n μ hμ hc C X I h23 H hH hpos S.b S.b_nondegenerate) fun α hscale ↦ ?_
  have hα := hscale.1
  have hαpos := hscale.2
  refine Exists.elim (GKModule.InvariantHermitianForm.pair_occurring_type_has_nonisotropic_vector
    (compactLeviRealPointHom r (c₂)) (compactLeviRealPointHom_separating r (c₂))
    (fun k ↦ compactLeviRealPointHom_fixed r (c₂) k) S.HW
    (continuous_compactLeviRealPointHom_evaluation r (c₂)) S.W_irreducible S.HW_ne_zero σ hσ) fun w hw ↦ ?_
  refine Exists.elim (tensorFactor_common_positive_sign
    S.E.toLinearMap S.E_bijective.1 S.HY.toForm S.HW.toForm S.b.toForm
    (fun u v ↦ S.E_form u u v v) α hα (pairFormRealScale S.HW α).hermitian
    (σ.isotypic S.W.coaction) w hw.1 hw.2) fun ε hsigned ↦ ?_
  refine ⟨ε, hsigned.1, hsigned.2.1, ?_⟩
  intro ν hν τ θ hθ hlow
  exact hsigned.2.2 (τ.isotypic S.Y.coaction)
    ((originalContentLocalProductLeviType s 1 zero_lt_one θ).isotypic (T).coaction)
    (fun u hu v hv ↦ coarseSelectedLevi_product_tmul_mem n μ hμ hc C X I h23 S τ σ θ hθ hu hv)
    (hαpos ν hν _ hlow)

end ClassicalFPP.SectionFour
