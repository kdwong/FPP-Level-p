import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourCoarseFactorNormalization
import ClassicalFPP.SectionFourCoarseUnitaryWitnessTypes
import ClassicalFPP.SectionFourCoarseReversedLowest
import ClassicalFPP.SectionFourActualUnitaryPredicateTransport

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

/-- Equality with the tensor product form on all pure-tensor cross-values. -/
def TensorFormIdentity
    {U W Z : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
    (E : U ⊗[ℂ] W → Z) (B : Z →ₗ⋆[ℂ] Z →ₗ[ℂ] ℂ)
    (BU : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (BW : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) : Prop :=
  ∀ y y' w w', B (E (y ⊗ₜ[ℂ] w)) (E (y' ⊗ₜ[ℂ] w')) = BU y y' * BW w w'

universe u

/-- Nondegeneracy and positivity on the prescribed unitary lowest type
and every permitted single-block reversal, for one fixed form. -/
def UnitaryPrescribedLowestPositivity
    {A g : Type u} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
    (F : UnitarySignatureContext P p q) (Y : Representations.{u} P)
    (H : Y.InvariantHermitianForm F.conjugation) (d : UnitaryBlockDatum p q) : Prop :=
  H.toForm.Nondegenerate ∧ F.PositiveOnModule Y H d.lowestWeight ∧
    ∀ k : Fin d.length, (d.block k).IsParallelogram →
      (∀ t, (d.block k).exponent t ≠ 0) →
      ∃ f : F.representation (d.reversed k) ≅ Y,
        F.PositiveOn (d.reversed k) (H.pullback f.hom) (d.reversed k).lowestWeight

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

local notation "P₁" => originalGradedLeviPair (p + q) (c₁)
local notation "Γ₁" => originalGradedLeviPairConjugation (p + q) (c₁)

/-- The actual factor form in a supplied realization of the same full
real unitary pair. Every form value is unchanged. -/
def coarseUnitaryFactorForm (S : Factors) (F : UnitarySignatureContext (P₁) p q)
    (hγ : F.conjugation = Γ₁) : S.Y.InvariantHermitianForm F.conjugation :=
  formOfConjugationEq hγ S.HY

theorem coarseUnitaryFactorForm_toForm (S : Factors) (F : UnitarySignatureContext (P₁) p q)
    (hγ : F.conjugation = Γ₁) :
    (coarseUnitaryFactorForm n μ hμ hc C X I h23 S F hγ).toForm = S.HY.toForm :=
  formOfConjugationEq_toForm hγ S.HY

set_option allowUnsafeReducibility true in
attribute [local reducible] LeviTensorFactors.realScale

set_option Elab.async false in
set_option maxHeartbeats 7200000 in
/-- Ambient first-level positivity gives one reciprocal normalization
of the actual unitary factor and its fixed spectator. The resulting
unitary form is positive on the prescribed lowest type and on every
permitted reversed prescribed type, and the original product form is
unchanged. Occurrences and full-Levi minima are consequences. -/
theorem coarseSelectedLevi_unitary_positive_normalization
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation n) X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation n) (D) X, v ≠ 0 → 0 < (H.toForm v v).re)
    (hI : I.weight = originalNativeCompactWeight n (fun i ↦ (μ i : ℂ)))
    (S : Factors) (F : UnitarySignatureContext (P₁) p q) (hγ : F.conjugation = Γ₁)
    (hcompact : ∀ η hη, (contentLocalNativeUnitaryCompactCoordinates s 1 zero_lt_one).HasHighestWeight
      (F.compactType η hη) η)
    (M : UnitaryMatrixCoordinates F) (hM : M.RealizesBlockData)
    (hrev : F.ParallelogramReversalStatement)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hlocal : contentLocalTwistedWeight s 1 μ = d.lowestWeight)
    (e : F.representation d ≅ S.Y) :
    ∃ (scale : ℝ) (hscale : scale ≠ 0), (scale = 1 ∨ scale = -1) ∧
      let Spos := S.realScale scale hscale
      let HY := coarseUnitaryFactorForm n μ hμ hc C X I h23 Spos F hγ
      TensorFormIdentity S.E S.b.toForm Spos.HY.toForm Spos.HW.toForm ∧
        UnitaryPrescribedLowestPositivity F S.Y HY d := by
  refine Exists.elim (coarseSelectedLevi_prescribed_spectator n μ hμ hc C X I h23 hI S)
    fun σ hspec ↦ ?_
  have hσ := hspec.1
  refine Exists.elim hspec.2 fun w hw ↦ ?_
  refine Exists.elim (coarseFactors_normalize_lowest_products n μ hμ hc C X I h23 H hH hpos S σ hσ)
    fun scale hnormalized ↦ ?_
  refine Exists.elim hnormalized fun hscale hscaled ↦ ?_
  have hpositive := hscaled.2
  let Spos := S.realScale scale hscale
  let HY := coarseUnitaryFactorForm n μ hμ hc C X I h23 Spos F hγ
  have hform : HY.toForm = Spos.HY.toForm :=
    coarseUnitaryFactorForm_toForm n μ hμ hc C X I h23 Spos F hγ
  have hnd₀ := Representations.InvariantHermitianForm.pair_nondegenerate_of_irreducible
    (compactLeviRealPointHom (p + q) (c₁)) (compactLeviRealPointHom_separating (p + q) (c₁))
    (fun k ↦ compactLeviRealPointHom_fixed (p + q) (c₁) k)
    Spos.HY Spos.Y_irreducible Spos.HY_ne_zero
  have hnd : HY.toForm.Nondegenerate := Eq.mpr (congrArg (fun B : S.Y.V →ₗ⋆[ℂ] S.Y.V →ₗ[ℂ] ℂ ↦ B.Nondegenerate) hform) hnd₀
  refine Exists.elim ((F.isLowestOnModule_pairIso_iff e d.lowestWeight).mp ((hM d hd).1)) fun hκ hlow ↦ ?_
  have hτ := hlow.1
  refine Exists.elim (coarseUnitary_type_occurrence n μ hμ hc C S.Y S.W
    (T).coaction S.E S.E_bijective μ d.lowestWeight hlocal (fun _ _ ↦ rfl)
    (F.compactType d.lowestWeight hκ) (hcompact _ hκ) hτ σ hσ w hw) fun θ htype ↦ ?_
  have hmin := coarseSelectedLevi_lowest_of_same_norm n μ hμ hc C X I h23 hI μ
    (originalContentLocalProductLeviType s 1 zero_lt_one θ) htype.2.1 htype.2.2 rfl
  have hbase : F.PositiveOnModule S.Y HY d.lowestWeight := by
    refine ⟨hκ, hτ, ?_⟩
    intro y hy hne
    exact Eq.mpr (congrArg (fun B : S.Y.V →ₗ⋆[ℂ] S.Y.V →ₗ[ℂ] ℂ ↦ 0 < (B y y).re) hform)
      (hpositive μ hμ _ θ htype.1 hmin y hy hne)
  refine ⟨scale, hscale, hscaled.1, Spos.E_form, hnd, hbase, ?_⟩
  intro k hk hx
  refine Exists.elim (F.actualModule_permitted_reversal S.Y HY M hM hrev d k hd hk hx e)
    fun f hrevType ↦ ?_
  refine Exists.elim hrevType.1 fun hκ' hlow' ↦ ?_
  have hτ' := hlow'.1
  let ν := contentLocalReversedRow s 1 d k μ
  have hlocal' : contentLocalTwistedWeight s 1 ν = (d.reversed k).lowestWeight :=
    contentLocalReversedRow_twistedWeight s 1 d k zero_lt_one μ hlocal
  have hout := contentLocalReversedRow_outside_abs_level s 1 d k zero_lt_one μ
  refine Exists.elim (coarseUnitary_type_occurrence n μ hμ hc C S.Y S.W
    (T).coaction S.E S.E_bijective ν (d.reversed k).lowestWeight hlocal' hout
    (F.compactType (d.reversed k).lowestWeight hκ') (hcompact _ hκ') hτ' σ hσ w hw) fun θ' htype' ↦ ?_
  have hminRev := coarseSelectedLevi_reversed_lowest_of_occurrence
    n μ hμ hc C X I h23 hI d k hd hk hlocal
      (originalContentLocalProductLeviType s 1 zero_lt_one θ') htype'.2.1 htype'.2.2
  have hp' : F.PositiveOnModule S.Y HY (d.reversed k).lowestWeight := by
    refine ⟨hκ', hτ', ?_⟩
    intro y hy hne
    exact Eq.mpr (congrArg (fun B : S.Y.V →ₗ⋆[ℂ] S.Y.V →ₗ[ℂ] ℂ ↦ 0 < (B y y).re) hform)
      (hpositive ν hminRev.2.2.2.2 _ θ' htype'.1 hminRev.1 y hy hne)
  exact ⟨f, hrevType.2.1.mpr hp'⟩

end ClassicalFPP.SectionFour
