import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourSymplecticTheorem23
import ClassicalFPP.SectionFourCoarseBottomInput
import ClassicalFPP.SectionFourCoarseCompactTransfer
import ClassicalFPP.SectionFourCoarseFactors
import ClassicalFPP.SectionFourCoarseUnitaryWitnessTypes
import ClassicalFPP.SectionFourCoarseReversedLowest
import ClassicalFPP.SectionFourActualUnitaryPredicateTransport

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option diagnostics true
set_option Elab.async false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification

variable {n : ℕ}
  (X : HC.{0} (splitSymplecticPresentation (n + 1)).pair)
  (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
  (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).IsIrreducible)
  (hlowδ : (originalNativeCompactWeightData (n + 1)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).coaction δ)
  (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
    (originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ))))
  (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair (n + 1)))

set_option backward.isDefEq.respectTransparency.types true

local notation "D" => originalNativeCompactWeightData (n + 1)
local notation "C" => coarseContentBottomLayerCartan (n + 1) μ hμ hc
local notation "I" => coarseContentBottomLayerInput (n + 1) μ hμ hc X δ hX hlowδ hδ
local notation "Q" => coarseContentParabolic (n + 1) μ hμ hc
local notation "Z" => (I).selectedLevi h23
local notation "s" => signContentGrading (signedContent μ)
local notation "T" => pairCharacterTwist (coarseDeterminantCharacter (n + 1) (signedContent μ)) (Z).inducing
local notation "ζ" => coarseContentTwistedWeight (n + 1) μ hμ hc (C)
local notation "p" => (contentLevelIndexSet s 1).card
local notation "q" => (contentLevelIndexSet s (-1)).card
local notation "r" => (contentLocalComplementSet s 1).card
local notation "Axes" => contentLocalProductAxes s 1 zero_lt_one
local notation "c₁" => s ∘ (Axes).symm ∘ Sum.inl
local notation "c₂" => s ∘ (Axes).symm ∘ Sum.inr
local notation "P₁" => originalGradedLeviPair (p + q) (c₁)
local notation "Γ₁" => originalGradedLeviPairConjugation (p + q) (c₁)
local notation "A₂" => compactLeviCoordinateAlgebra r (c₂)
local notation "Bfull" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra (n + 1) s
local notation "Factors" => CoarseSelectedLeviFactors (n + 1) μ hμ hc (C) X (I) h23

/-- The actual factor form, expressed using the supplied identical real conjugation. -/
def coarseLemma42_unitaryForm (S : Factors) (F : UnitarySignatureContext (P₁) p q)
    (hγ : F.conjugation = Γ₁) : S.Y.InvariantHermitianForm F.conjugation :=
  formOfConjugationEq hγ S.HY

/-- Reversal gives a lowest compact type of the same original representation,
and preserves the absolute shifted sites and the signs of the contents. -/
def CoarseLemma42ReversedLowest (ν : Fin (n + 1) → ℤ) : Prop :=
  (∃ τ : LeviCompactType Bfull, (C).IsLeviLowest (T) τ (ζ ν)) ∧
  (∃ δ' : CompactType (compactSymplecticCoordinateAlgebra (n + 1)),
    (D).IsHighestWeight δ' (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))) ∧
      (D).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) X).coaction δ') ∧
  absoluteSites ν = absoluteSites μ ∧ signContentGrading (signedContent ν) = s ∧ Antitone ν

/-- Transfer on the full merged unitary factor, including witnesses whose
two indices belong to distinct nonzero absolute-content levels. -/
def CoarseLemma42Transfer (S : Factors) (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) : Prop :=
  ∀ (F : UnitarySignatureContext (P₁) p q) (hγ : F.conjugation = Γ₁),
    (∀ weight hweight, (contentLocalNativeUnitaryCompactCoordinates s 1 zero_lt_one).HasHighestWeight
      (F.compactType weight hweight) weight) →
    let HY := coarseLemma42_unitaryForm X μ hμ hc δ hX hlowδ hδ h23 S F hγ
    (∀ ε i j,
      F.PositiveOnModule S.Y HY (contentLocalTwistedWeight s 1 μ) →
      F.DirectionalWitnessOnModule S.Y HY (contentLocalTwistedWeight s 1 μ) ε i j →
      IsFoldedRowDominant μ (unfoldedDirectionalWeight μ ε
        (contentLevelIndex s 1 i) (contentNegativeLevelIndex s 1 j)) →
      OriginalLemma42Conclusion X H μ ε (contentLevelIndex s 1 i) (contentNegativeLevelIndex s 1 j)) ∧
    (∀ (M : UnitaryMatrixCoordinates F), M.RealizesBlockData → F.ParallelogramReversalStatement →
      ∀ (d : UnitaryBlockDatum p q) (k : Fin d.length),
        d.IsValid → (d.block k).IsParallelogram → contentLocalTwistedWeight s 1 μ = d.lowestWeight →
        (F.representation d ≅ S.Y) →
        (Nonempty (F.representation (d.reversed k) ≅ S.Y) ↔ ∀ t, (d.block k).exponent t ≠ 0) ∧
        ((∀ t, (d.block k).exponent t ≠ 0) →
          let ν := contentLocalReversedRow s 1 d k μ
          ∃ f : F.representation (d.reversed k) ≅ S.Y,
            CoarseLemma42ReversedLowest X μ hμ hc δ hX hlowδ hδ h23 ν ∧
            ∀ ε i j,
              F.PositiveOn (d.reversed k) (HY.pullback f.hom) (d.reversed k).lowestWeight →
              F.DirectionalWitness (d.reversed k) (HY.pullback f.hom) ε i j →
              IsFoldedRowDominant ν (unfoldedDirectionalWeight ν ε
                (contentLevelIndex s 1 i) (contentNegativeLevelIndex s 1 j)) →
              OriginalLemma42Conclusion X H ν ε
                (contentLevelIndex s 1 i) (contentNegativeLevelIndex s 1 j)))

/-- Transfer for any actual tensor factorization, including reciprocal
real rescalings of its factor forms. -/
theorem coarse_lemma42_transfer_factors (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X)
    (hH : H.Nondegenerate) (S : Factors) :
    CoarseLemma42Transfer X μ hμ hc δ hX hlowδ hδ h23 S H := by
  obtain ⟨σ, hσ, w, hw⟩ := coarseSelectedLevi_prescribed_spectator
    (n + 1) μ hμ hc (C) X (I) h23 rfl S
  intro F hγ hcompact
  let HY := coarseLemma42_unitaryForm X μ hμ hc δ hX hlowδ hδ h23 S F hγ
  have hHY : HY.toForm = S.HY.toForm := formOfConjugationEq_toForm hγ S.HY
  have hform : ∀ y w, S.b.toForm (S.E (y ⊗ₜ[ℂ] w)) (S.E (y ⊗ₜ[ℂ] w)) =
      HY.toForm y y * S.HW.toForm w w := by
    intro y w
    exact (S.E_form y y w w).trans
      (congrArg (fun B : S.Y.V →ₗ⋆[ℂ] S.Y.V →ₗ[ℂ] ℂ ↦
        B y y * S.HW.toForm w w) hHY).symm
  have htransfer (ν : Fin (n + 1) → ℤ) (hν : Antitone ν)
      (hsign : signContentGrading (signedContent ν) = s)
      (hout : ∀ i, |s i| ≠ 1 → ν i = μ i)
      (τ : LeviCompactType Bfull) (hmin : (C).IsLeviLowest (T) τ (ζ ν))
      (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
      (hpos : F.PositiveOnModule S.Y HY (contentLocalTwistedWeight s 1 ν))
      (hwit : F.DirectionalWitnessOnModule S.Y HY (contentLocalTwistedWeight s 1 ν) ε i j)
      (hrows : IsFoldedRowDominant ν (unfoldedDirectionalWeight ν ε
        (contentLevelIndex s 1 i) (contentNegativeLevelIndex s 1 j))) :
      OriginalLemma42Conclusion X H ν ε
        (contentLevelIndex s 1 i) (contentNegativeLevelIndex s 1 j) := by
    obtain ⟨_, _, θ₀, θ₁, _, _, ho₀, _, hh₀, hh₁, u, v, hu, hv, hs, _⟩ :=
      coarseUnitary_directional_witness_types (n + 1) μ hμ hc (C) F hcompact
        S.Y S.W HY S.HW S.W_irreducible S.HW_ne_zero (T).coaction S.E S.b.toForm
        hform σ hσ w hw ν hout ε i j hpos hwit
    let τ₀ := originalContentLocalProductLeviType s 1 zero_lt_one θ₀
    let τ₁ := originalContentLocalProductLeviType s 1 zero_lt_one θ₁
    have hlow : (C).IsLeviLowest (T) τ₀ (ζ ν) := ⟨ho₀, hh₀, hmin.2.2⟩
    have hp : 0 < signedContent ν (contentLevelIndex s 1 i) :=
      signContentGrading_eq_one_iff.mp ((congrFun hsign (contentLevelIndex s 1 i)).trans
        (contentLevelIndex_level s 1 i))
    have hn : signedContent ν (contentNegativeLevelIndex s 1 j) < 0 :=
      signContentGrading_eq_neg_one_iff.mp ((congrFun hsign (contentNegativeLevelIndex s 1 j)).trans
        (contentNegativeLevelIndex_level s 1 j))
    obtain ⟨hnext, hstrip, hindef⟩ := coarse_lemma42_compact_transfer μ hμ hc (C) (I) h23 H hH
      S.b S.b_nondegenerate ν hν ε (contentLevelIndex s 1 i) (contentNegativeLevelIndex s 1 j)
      hp hn hrows τ₀ τ₁ hlow hh₁ ⟨u, hu⟩ ⟨v, hv⟩ hs
    exact ⟨hν, hnext, by cases ε <;> simpa only [IsDirectionalHorizontalTwoStrip] using hstrip,
      adjacent_content_bound ν hν, hindef⟩
  constructor
  · intro ε i j hpos hwit hrows
    exact htransfer μ hμ rfl (fun _ _ ↦ rfl) _
      (coarseSelectedLevi_twisted_lowest (n + 1) μ hμ hc (C) X (I) h23 rfl) ε i j hpos hwit hrows
  · intro M hM hrev d k hd hk hlocal e
    refine ⟨F.actualModule_reversal_pairIso_iff S.Y hrev d k hd hk e, ?_⟩
    intro hx
    let ν := contentLocalReversedRow s 1 d k μ
    have hνlocal : contentLocalTwistedWeight s 1 ν = (d.reversed k).lowestWeight :=
      contentLocalReversedRow_twistedWeight s 1 d k zero_lt_one μ hlocal
    have hout := contentLocalReversedRow_outside_abs_level s 1 d k zero_lt_one μ
    let rev := F.actualModule_permitted_reversal S.Y HY M hM hrev d k hd hk hx e
    let f := rev.choose
    let hrevData := rev.choose_spec
    let hκ := hrevData.1.1
    let hocc := hrevData.1.2.1
    let hpositive := hrevData.2.1
    let hwitness := hrevData.2.2
    let lift := coarseUnitary_type_occurrence (n + 1) μ hμ hc (C)
      S.Y S.W («Z» := (T).V) (T).coaction S.E S.E_bijective
    let κ := (d.reversed k).lowestWeight
    let τₐ := F.compactType κ hκ
    have hτₐ := hcompact κ hκ
    have hθ := lift ν κ hνlocal hout τₐ hτₐ hocc σ hσ w hw
    obtain ⟨θ, _, ho, hh⟩ := hθ
    let τ := originalContentLocalProductLeviType s 1 zero_lt_one θ
    have hI : (I).weight = originalNativeCompactWeight (n + 1) (fun i ↦ (μ i : ℂ)) := rfl
    let minimum := coarseSelectedLevi_reversed_lowest_of_occurrence (n + 1) μ hμ hc (C)
      X (I) h23 hI d k hd hk hlocal τ ho
    let proof := minimum hh
    let hmin := proof.1
    let hδ' := proof.2.1
    let hsites := proof.2.2.1
    let hsign := proof.2.2.2.1
    let hν := proof.2.2.2.2
    refine ⟨f, ⟨⟨τ, hmin⟩, hδ', hsites, hsign, hν⟩, ?_⟩
    intro ε i j hpos hwit hrows
    exact htransfer ν hν hsign hout τ hmin ε i j
      (by simpa only [hνlocal] using hpositive.mp hpos)
      (by simpa only [hνlocal] using (hwitness ε i j).mp hwit) hrows

/-- Lemma 4.2 for all nonzero content levels. The actual factorization
is constructed, and no whole-Levi occurrence or reversed minimum is assumed. -/
theorem original_lemma42_all_content_levels (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (n + 1)) X) (hH : H.Nondegenerate) :
    (∀ a : Fin n, signedContent μ a.castSucc - signedContent μ a.succ ≤
      (μ a.castSucc : ℝ) - μ a.succ + 1) ∧
    ∃ S : CoarseSelectedLeviFactors (n + 1) μ hμ hc (C) X (I) (symplecticTheorem23 (n + 1)),
      CoarseLemma42Transfer X μ hμ hc δ hX hlowδ hδ (symplecticTheorem23 (n + 1)) S H := by
  have hsel := symplecticTheorem23 (n + 1)
  refine ⟨adjacent_content_bound μ hμ, ?_⟩
  obtain ⟨S⟩ := coarseSelectedLevi_factors_exist (n + 1) μ hμ hc (C) X (I) hsel H hH
  exact ⟨S, coarse_lemma42_transfer_factors X μ hμ hc δ hX hlowδ hδ hsel H hH S⟩

end ClassicalFPP.SectionFour
